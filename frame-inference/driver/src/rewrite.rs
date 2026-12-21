use crate::schema::{
    AnalyzerFunctionReport, AppliedFunctionEdit, JsonFieldStep, UneditableProposal,
};
use proc_macro2::{LineColumn, Span as PmSpan};
use quote::ToTokens;
use std::collections::BTreeMap;
use std::path::Path;
use verus_syn::parse::{Parse, ParseStream};
use verus_syn::spanned::Spanned;
use verus_syn::{FnArgKind, ImplItem, Item, Pat, Signature};

/// Parses all items inside a `verus! { ... }` macro invocation, matching `builtin_macros/src/syntax.rs`.
struct VerusItems {
    items: Vec<Item>,
}

impl Parse for VerusItems {
    fn parse(input: ParseStream) -> verus_syn::Result<Self> {
        let mut items = Vec::new();
        while !input.is_empty() {
            items.push(input.parse()?);
        }
        Ok(VerusItems { items })
    }
}

/// Converts `proc_macro2::LineColumn` (1-based line, 0-based Unicode char column) to exact UTF-8 byte offsets.
struct LineIndex {
    line_starts: Vec<usize>,
    total_len: usize,
}

impl LineIndex {
    fn new(src: &str) -> Self {
        let mut line_starts = vec![0usize];
        for (idx, b) in src.bytes().enumerate() {
            if b == b'\n' {
                line_starts.push(idx + 1);
            }
        }
        Self { line_starts, total_len: src.len() }
    }

    fn byte_offset(&self, src: &str, lc: LineColumn) -> Option<usize> {
        if lc.line == 0 || lc.line > self.line_starts.len() {
            return None;
        }
        let line_start = self.line_starts[lc.line - 1];
        let line_end = if lc.line < self.line_starts.len() {
            self.line_starts[lc.line]
        } else {
            self.total_len
        };
        let line_slice = &src[line_start..line_end];
        if lc.column == 0 {
            return Some(line_start);
        }
        let mut char_idx = 0usize;
        for (rel_byte, _) in line_slice.char_indices() {
            if char_idx == lc.column {
                return Some(line_start + rel_byte);
            }
            char_idx += 1;
        }
        if char_idx == lc.column {
            Some(line_end)
        } else {
            None
        }
    }

    fn span_bytes(&self, src: &str, sp: PmSpan) -> Option<(usize, usize)> {
        let start = self.byte_offset(src, sp.start())?;
        let end = self.byte_offset(src, sp.end())?;
        if start <= end && end <= src.len() {
            Some((start, end))
        } else {
            None
        }
    }
}

#[derive(Clone)]
struct EditableFn {
    /// Enclosing module/impl names for diagnostics and disambiguation.
    enclosing: Vec<String>,
    name: String,
    ident_bytes: (usize, usize),
    sig_start: usize,
    brace_start: usize,
    sig: Signature,
}

fn collect_editable_fns(src: &str) -> Result<Vec<EditableFn>, String> {
    let file = verus_syn::parse_file(src).map_err(|e| format!("verus_syn parse error: {e}"))?;
    let line_idx = LineIndex::new(src);
    let mut out = Vec::new();
    let mut enclosing = Vec::new();
    collect_from_items(&file.items, src, &line_idx, false, &mut enclosing, &mut out)?;
    Ok(out)
}

fn is_verus_macro_path(path: &verus_syn::Path) -> bool {
    path.segments
        .last()
        .map(|s| s.ident == "verus" || s.ident == "verus_")
        .unwrap_or(false)
}

fn collect_from_items(
    items: &[Item],
    src: &str,
    line_idx: &LineIndex,
    inside_verus: bool,
    enclosing: &mut Vec<String>,
    out: &mut Vec<EditableFn>,
) -> Result<(), String> {
    for item in items {
        match item {
            Item::Macro(m) if !inside_verus && is_verus_macro_path(&m.mac.path) => {
                let parsed: VerusItems = verus_syn::parse2(m.mac.tokens.clone())
                    .map_err(|e| format!("failed to parse `verus!` block: {e}"))?;
                collect_from_items(&parsed.items, src, line_idx, true, enclosing, out)?;
            }
            Item::Fn(item_fn) if inside_verus => {
                if let (Some(ident_bytes), Some((sig_start, _)), Some((brace_start, _))) = (
                    line_idx.span_bytes(src, item_fn.sig.ident.span()),
                    line_idx.span_bytes(src, item_fn.sig.fn_token.span()),
                    line_idx.span_bytes(src, item_fn.block.brace_token.span.open()),
                ) {
                    out.push(EditableFn {
                        enclosing: enclosing.clone(),
                        name: item_fn.sig.ident.to_string(),
                        ident_bytes,
                        sig_start,
                        brace_start,
                        sig: item_fn.sig.clone(),
                    });
                }
            }
            Item::Mod(item_mod) => {
                if let Some((_, sub_items)) = &item_mod.content {
                    enclosing.push(item_mod.ident.to_string());
                    collect_from_items(sub_items, src, line_idx, inside_verus, enclosing, out)?;
                    enclosing.pop();
                }
            }
            Item::Impl(item_impl) if inside_verus && item_impl.trait_.is_none() => {
                let ty_label = item_impl.self_ty.to_token_stream().to_string();
                enclosing.push(format!("impl:{ty_label}"));
                for impl_item in &item_impl.items {
                    if let ImplItem::Fn(impl_fn) = impl_item {
                        if let (Some(ident_bytes), Some((sig_start, _)), Some((brace_start, _))) = (
                            line_idx.span_bytes(src, impl_fn.sig.ident.span()),
                            line_idx.span_bytes(src, impl_fn.sig.fn_token.span()),
                            line_idx.span_bytes(src, impl_fn.block.brace_token.span.open()),
                        ) {
                            out.push(EditableFn {
                                enclosing: enclosing.clone(),
                                name: impl_fn.sig.ident.to_string(),
                                ident_bytes,
                                sig_start,
                                brace_start,
                                sig: impl_fn.sig.clone(),
                            });
                        }
                    }
                }
                enclosing.pop();
            }
            _ => {}
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct TextEdit {
    start: usize,
    end: usize,
    replacement: String,
    fun_path: String,
    ident_bytes: (usize, usize),
    clauses: Vec<String>,
}

/// Resolves `(param_idx, slot_path)` against `sig.inputs[param_idx]` in the unexpanded source
/// signature, descending into destructuring tuple/struct patterns (`(a, _)`, `Handle { pair }`,
/// `Handle { pair: (s, _) }`, etc.) when present.
///
/// Returns `(ident_name, remaining_slot_path, is_destructured)`:
/// - `is_destructured == false`: top-level `self` or `Pat::Ident`, so pre-state uses `old(...)`.
/// - `is_destructured == true`: destructured sub-binding (Verus forbids `old(a)` on local
///   destructured bindings and treats bare `a.field` / `*a` as the entry pre-state).
/// - `None`: the slot is matched by a wildcard `_`, omitted via `..`, or otherwise unnamable.
fn resolve_signature_slot<'a>(
    sig: &Signature,
    param_idx: usize,
    slot_path: &'a [JsonFieldStep],
) -> Option<(String, &'a [JsonFieldStep], bool)> {
    let arg = sig.inputs.iter().nth(param_idx)?;
    match &arg.kind {
        FnArgKind::Receiver(_) => Some(("self".to_string(), slot_path, false)),
        FnArgKind::Typed(pat_ty) => resolve_pat_slot(&pat_ty.pat, slot_path, false),
    }
}

fn resolve_pat_slot<'a>(
    pat: &Pat,
    rem: &'a [JsonFieldStep],
    destructured: bool,
) -> Option<(String, &'a [JsonFieldStep], bool)> {
    match pat {
        Pat::Paren(p) => resolve_pat_slot(&p.pat, rem, destructured),
        Pat::Type(p) => resolve_pat_slot(&p.pat, rem, destructured),
        Pat::Ident(pat_ident) => {
            if pat_ident.by_ref.is_some() || pat_ident.subpat.is_some() {
                return None;
            }
            Some((pat_ident.ident.to_string(), rem, destructured))
        }
        Pat::Tuple(pat_tuple) => {
            let step = rem.first()?;
            if !step.is_tuple {
                return None;
            }
            let idx: usize = step.field.parse().ok()?;
            let rest_pos = pat_tuple.elems.iter().position(|e| matches!(e, Pat::Rest(_)));
            if let Some(rp) = rest_pos {
                if idx >= rp {
                    return None;
                }
            }
            let elem = pat_tuple.elems.iter().nth(idx)?;
            resolve_pat_slot(elem, &rem[1..], true)
        }
        Pat::TupleStruct(pat_ts) => {
            let step = rem.first()?;
            if !step.is_tuple {
                return None;
            }
            let idx: usize = step.field.parse().ok()?;
            let rest_pos = pat_ts.elems.iter().position(|e| matches!(e, Pat::Rest(_)));
            if let Some(rp) = rest_pos {
                if idx >= rp {
                    return None;
                }
            }
            let elem = pat_ts.elems.iter().nth(idx)?;
            resolve_pat_slot(elem, &rem[1..], true)
        }
        Pat::Struct(pat_struct) => {
            let step = rem.first()?;
            let field_pat = pat_struct.fields.iter().find(|fp| match &fp.member {
                verus_syn::Member::Named(id) => *id == step.field,
                verus_syn::Member::Unnamed(idx) => idx.index.to_string() == step.field,
            })?;
            resolve_pat_slot(&field_pat.pat, &rem[1..], true)
        }
        _ => None,
    }
}

fn line_indent_at(src: &str, byte_pos: usize) -> String {
    let line_start = src[..byte_pos].rfind('\n').map(|i| i + 1).unwrap_or(0);
    src[line_start..byte_pos]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

const AUTO_DERIVED_COMMENT: &str = " /* > auto-derived */";

/// Advance past horizontal whitespace and optional same-line comments (`// ...` or single-line
/// `/* ... */`), stopping right AFTER the newline if one is found.
fn advance_past_same_line_comment(src: &str, from: usize, limit: usize) -> Option<usize> {
    let slice = &src[from..limit];
    let mut i = 0usize;
    let bytes = slice.as_bytes();
    loop {
        while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
            i += 1;
        }
        if i < bytes.len() && bytes[i] == b'\r' {
            i += 1;
        }
        if i < bytes.len() && bytes[i] == b'\n' {
            return Some(from + i + 1);
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'\n' {
                return Some(from + i + 1);
            }
            return None;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            let mut j = i + 2;
            let mut closed = false;
            while j + 1 < bytes.len() {
                if bytes[j] == b'\n' {
                    return None;
                }
                if bytes[j] == b'*' && bytes[j + 1] == b'/' {
                    i = j + 2;
                    closed = true;
                    break;
                }
                j += 1;
            }
            if !closed {
                return None;
            }
            continue;
        }
        return None;
    }
}

fn render_clause_for_slot(
    ident: &str,
    rem_slot_path: &[JsonFieldStep],
    referent_path: &[JsonFieldStep],
    is_destructured: bool,
) -> String {
    let mut slot_expr = ident.to_string();
    for step in rem_slot_path {
        slot_expr.push('.');
        slot_expr.push_str(&step.field);
    }
    if referent_path.is_empty() {
        if is_destructured {
            format!("*final({}) == *{}", slot_expr, slot_expr)
        } else {
            format!("*final({}) == *old({})", slot_expr, slot_expr)
        }
    } else {
        let mut ref_suffix = String::new();
        for step in referent_path {
            ref_suffix.push('.');
            ref_suffix.push_str(&step.field);
        }
        if is_destructured {
            format!("final({}){} == {}{}", slot_expr, ref_suffix, slot_expr, ref_suffix)
        } else {
            format!("final({}){} == old({}){}", slot_expr, ref_suffix, slot_expr, ref_suffix)
        }
    }
}

/// Computes the exact byte-range `TextEdit` to add `clauses` to `target_fn` in `src`.
fn plan_fn_edit(
    src: &str,
    line_idx: &LineIndex,
    target_fn: &EditableFn,
    fun_path: &str,
    clauses: Vec<String>,
) -> Result<TextEdit, String> {
    let fn_indent = line_indent_at(src, target_fn.sig_start);

    if let Some(ensures) = &target_fn.sig.spec.ensures {
        // Append to existing `ensures` clause.
        let exprs = &ensures.exprs.exprs;
        let Some(last_pair) = exprs.pairs().last() else {
            return Err("existing `ensures` clause has no expressions".to_string());
        };
        let last_expr_end = line_idx
            .span_bytes(src, last_pair.value().span())
            .ok_or("failed to compute span of last ensures expression")?
            .1;
        let first_expr_start = line_idx
            .span_bytes(src, exprs.first().unwrap().span())
            .ok_or("failed to compute span of first ensures expression")?
            .0;
        let ensures_kw_start = line_idx
            .span_bytes(src, ensures.token.span())
            .ok_or("failed to compute span of `ensures` keyword")?
            .0;

        // Determine clause indentation: match existing clause line indent if multiline, else fn_indent + 8 spaces.
        let ensures_kw_line_start = src[..ensures_kw_start].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let first_expr_line_start = src[..first_expr_start].rfind('\n').map(|i| i + 1).unwrap_or(0);
        let clause_indent = if first_expr_line_start > ensures_kw_line_start {
            line_indent_at(src, first_expr_start)
        } else {
            format!("{fn_indent}        ")
        };

        let next_bound = earliest_after_ensures(src, line_idx, target_fn)?;

        if let Some(comma) = last_pair.punct() {
            let comma_end = line_idx
                .span_bytes(src, comma.span())
                .ok_or("failed to compute span of trailing comma in ensures")?
                .1;
            if let Some(after_line) = advance_past_same_line_comment(src, comma_end, next_bound) {
                let mut replacement = String::new();
                for c in &clauses {
                    replacement.push_str(&clause_indent);
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                    replacement.push('\n');
                }
                Ok(TextEdit {
                    start: after_line,
                    end: after_line,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            } else {
                // Single-line `ensures a, {`
                let mut replacement = String::new();
                for c in &clauses {
                    replacement.push(' ');
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                }
                Ok(TextEdit {
                    start: comma_end,
                    end: comma_end,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            }
        } else {
            // No trailing comma after last ensures expression.
            // Insert `,` right at `last_expr_end`, preserving any same-line comment!
            if let Some(after_line) =
                advance_past_same_line_comment(src, last_expr_end, next_bound)
            {
                // Preserve exact text between `last_expr_end` and `after_line` (e.g. ` // comment\n`)
                let preserved_tail = &src[last_expr_end..after_line];
                let mut replacement = String::from(",");
                replacement.push_str(preserved_tail);
                for c in &clauses {
                    replacement.push_str(&clause_indent);
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                    replacement.push('\n');
                }
                Ok(TextEdit {
                    start: last_expr_end,
                    end: after_line,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            } else {
                // Same-line next token (e.g., `ensures a {` or `ensures a decreases n {`)
                let mut replacement = String::from(",");
                for c in &clauses {
                    replacement.push('\n');
                    replacement.push_str(&clause_indent);
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                }
                replacement.push('\n');
                replacement.push_str(&fn_indent);
                Ok(TextEdit {
                    start: last_expr_end,
                    end: last_expr_end,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            }
        }
    } else {
        // Insert a brand-new `ensures` clause in exact `SignatureSpec` order!
        let anchor_end = latest_before_ensures(src, line_idx, target_fn)?;
        let next_start = earliest_after_ensures(src, line_idx, target_fn)?;
        if anchor_end > next_start {
            return Err("invalid signature token ordering around ensures insertion point".to_string());
        }

        let ensures_indent = format!("{fn_indent}    ");
        let clause_indent = format!("{fn_indent}        ");

        if let Some(after_line) = advance_past_same_line_comment(src, anchor_end, next_start) {
            let mut replacement = String::new();
            replacement.push_str(&ensures_indent);
            replacement.push_str("ensures\n");
            for c in &clauses {
                replacement.push_str(&clause_indent);
                replacement.push_str(c);
                replacement.push(',');
                replacement.push_str(AUTO_DERIVED_COMMENT);
                replacement.push('\n');
            }
            Ok(TextEdit {
                start: after_line,
                end: after_line,
                replacement,
                fun_path: fun_path.to_string(),
                ident_bytes: target_fn.ident_bytes,
                clauses,
            })
        } else {
            // Single-line header: e.g. `fn tick(h: Handle<'_>) {`
            // Insert `\n    ensures\n        ..., /* > auto-derived */\n` between `anchor_end` and `next_start`,
            // consuming only horizontal whitespace immediately before `{` (if no comments between).
            let between = &src[anchor_end..next_start];
            let has_comment = between.contains("//") || between.contains("/*");
            if !has_comment {
                let mut replacement = String::new();
                replacement.push('\n');
                replacement.push_str(&ensures_indent);
                replacement.push_str("ensures\n");
                for c in &clauses {
                    replacement.push_str(&clause_indent);
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                    replacement.push('\n');
                }
                replacement.push_str(&fn_indent);
                Ok(TextEdit {
                    start: anchor_end,
                    end: next_start,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            } else {
                // There is a block comment between `anchor_end` and `next_start`; insert cleanly before `next_start`.
                let mut replacement = String::new();
                replacement.push('\n');
                replacement.push_str(&ensures_indent);
                replacement.push_str("ensures\n");
                for c in &clauses {
                    replacement.push_str(&clause_indent);
                    replacement.push_str(c);
                    replacement.push(',');
                    replacement.push_str(AUTO_DERIVED_COMMENT);
                    replacement.push('\n');
                }
                replacement.push_str(&fn_indent);
                Ok(TextEdit {
                    start: next_start,
                    end: next_start,
                    replacement,
                    fun_path: fun_path.to_string(),
                    ident_bytes: target_fn.ident_bytes,
                    clauses,
                })
            }
        }
    }
}

/// End byte of the latest token before `ensures` in `SignatureSpec` order.
fn latest_before_ensures(
    src: &str,
    line_idx: &LineIndex,
    target_fn: &EditableFn,
) -> Result<usize, String> {
    let spec = &target_fn.sig.spec;
    let candidates: [Option<PmSpan>; 8] = [
        spec.recommends.as_ref().map(|x| x.span()),
        spec.requires.as_ref().map(|x| x.span()),
        spec.atomic_spec.as_ref().map(|x| x.span()),
        spec.with.as_ref().map(|x| {
            x.outputs
                .as_ref()
                .map(|(_, p)| p.span())
                .or_else(|| x.inputs.last().map(|i| i.span()))
                .unwrap_or_else(|| x.with.span())
        }),
        spec.prover.as_ref().map(|x| x.span()),
        target_fn.sig.generics.where_clause.as_ref().map(|x| x.span()),
        match &target_fn.sig.output {
            verus_syn::ReturnType::Default => None,
            verus_syn::ReturnType::Type(_, _, _, ty) => Some(ty.span()),
        },
        Some(target_fn.sig.paren_token.span.close()),
    ];
    for sp_opt in candidates {
        if let Some(sp) = sp_opt {
            if let Some((_, end)) = line_idx.span_bytes(src, sp) {
                return Ok(end);
            }
        }
    }
    Err("could not locate signature anchor before ensures".to_string())
}

/// Start byte of the earliest token after `ensures` in `SignatureSpec` order.
fn earliest_after_ensures(
    src: &str,
    line_idx: &LineIndex,
    target_fn: &EditableFn,
) -> Result<usize, String> {
    let spec = &target_fn.sig.spec;
    let candidates: [Option<PmSpan>; 5] = [
        spec.default_ensures.as_ref().map(|x| x.span()),
        spec.returns.as_ref().map(|x| x.span()),
        spec.decreases.as_ref().map(|x| x.span()),
        spec.invariants.as_ref().map(|x| x.span()),
        spec.unwind.as_ref().map(|x| x.span()),
    ];
    for sp_opt in candidates {
        if let Some(sp) = sp_opt {
            if let Some((start, _)) = line_idx.span_bytes(src, sp) {
                return Ok(start);
            }
        }
    }
    Ok(target_fn.brace_start)
}

fn paths_refer_to_same_file(report_file: &str, target_file: &Path) -> bool {
    let p1 = Path::new(report_file);
    if p1 == target_file {
        return true;
    }
    match (std::fs::canonicalize(p1), std::fs::canonicalize(target_file)) {
        (Ok(c1), Ok(c2)) => c1 == c2,
        _ => p1.file_name() == target_file.file_name(),
    }
}

pub struct BatchRewriteResult {
    pub new_source: String,
    pub applied_edits: Vec<AppliedFunctionEdit>,
    pub skipped_proposals: Vec<UneditableProposal>,
}

/// Matches all proposed clauses in `functions` to unique editable sites in `src`,
/// applies nonoverlapping edits in reverse byte order, and verifies by reparsing
/// that ONLY the intended postcondition expressions changed.
pub fn apply_round_edits(
    src: &str,
    source_file_path: &Path,
    round: usize,
    functions: &[AnalyzerFunctionReport],
) -> Result<BatchRewriteResult, String> {
    let editable_fns = collect_editable_fns(src)?;
    let line_idx = LineIndex::new(src);

    let mut planned: Vec<TextEdit> = Vec::new();
    let mut deps_by_fn: BTreeMap<String, Vec<crate::schema::JsonCallDependency>> = BTreeMap::new();
    let mut skipped_proposals: Vec<UneditableProposal> = Vec::new();

    for func in functions {
        if func.status != "analyzed" || func.proposed_clauses.is_empty() {
            continue;
        }
        let raw_clauses: Vec<String> =
            func.proposed_clauses.iter().map(|c| c.rendered.clone()).collect();

        let Some(span) = &func.span else {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: raw_clauses,
                reason: "function has no resolved source span".to_string(),
            });
            continue;
        };

        if span.from_expansion {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: raw_clauses,
                reason: "function comes from macro expansion / generated item".to_string(),
            });
            continue;
        }

        if !paths_refer_to_same_file(&span.file, source_file_path) {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: raw_clauses,
                reason: format!("function belongs to a different file (`{}`)", span.file),
            });
            continue;
        }

        let r_start = span.byte_start as usize;
        let r_end = span.byte_end as usize;

        // Match by item name AND identifier byte span strictly inside VIR function signature span.
        let matches: Vec<&EditableFn> = editable_fns
            .iter()
            .filter(|ef| {
                ef.name == func.item_name
                    && ef.ident_bytes.0 >= r_start
                    && ef.ident_bytes.1 <= r_end
            })
            .collect();

        if matches.is_empty() {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: raw_clauses,
                reason: "could not match function inside supported `verus!` block".to_string(),
            });
            continue;
        }
        if matches.len() > 1 {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: raw_clauses,
                reason: format!("ambiguous source match ({} candidate items)", matches.len()),
            });
            continue;
        }

        let target_fn = matches[0];

        // Validate every proposed clause's slot can be named in the source signature.
        let mut editable_clauses = Vec::new();
        let mut unnamable_clauses = Vec::new();
        for clause in &func.proposed_clauses {
            match resolve_signature_slot(&target_fn.sig, clause.param_idx, &clause.slot_path) {
                Some((ident, rem_slot, is_destructured)) => {
                    editable_clauses.push(render_clause_for_slot(
                        &ident,
                        rem_slot,
                        &clause.referent_path,
                        is_destructured,
                    ));
                }
                None => {
                    unnamable_clauses.push(clause.rendered.clone());
                }
            }
        }

        if !unnamable_clauses.is_empty() {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: unnamable_clauses,
                reason: "parameter slot cannot be named in signature (e.g., wildcard `_` or omitted `..` pattern)".to_string(),
            });
        }

        if editable_clauses.is_empty() {
            continue;
        }

        // Verify every rendered clause parses as a valid `verus_syn::Expr`!
        let mut valid_clauses = Vec::new();
        let mut invalid_clauses = Vec::new();
        for c in editable_clauses {
            if verus_syn::parse_str::<verus_syn::Expr>(&c).is_ok() {
                valid_clauses.push(c);
            } else {
                invalid_clauses.push(c);
            }
        }
        if !invalid_clauses.is_empty() {
            skipped_proposals.push(UneditableProposal {
                round,
                fun_path: func.fun_path.clone(),
                clauses: invalid_clauses,
                reason: "rendered clause failed verus_syn expression parsing".to_string(),
            });
        }
        if valid_clauses.is_empty() {
            continue;
        }

        match plan_fn_edit(src, &line_idx, target_fn, &func.fun_path, valid_clauses) {
            Ok(edit) => {
                deps_by_fn.insert(func.fun_path.clone(), func.call_dependencies.clone());
                planned.push(edit);
            }
            Err(reason) => {
                skipped_proposals.push(UneditableProposal {
                    round,
                    fun_path: func.fun_path.clone(),
                    clauses: raw_clauses,
                    reason,
                });
            }
        }
    }

    if planned.is_empty() {
        return Ok(BatchRewriteResult {
            new_source: src.to_string(),
            applied_edits: vec![],
            skipped_proposals,
        });
    }

    // Sort by byte range ascending to check non-overlap, then apply in reverse byte order!
    planned.sort_by_key(|e| (e.start, e.end));
    for pair in planned.windows(2) {
        if pair[0].end > pair[1].start {
            return Err(format!(
                "overlapping source edits detected between `{}` and `{}`",
                pair[0].fun_path, pair[1].fun_path
            ));
        }
    }

    let mut new_source = src.to_string();
    for edit in planned.iter().rev() {
        new_source.replace_range(edit.start..edit.end, &edit.replacement);
    }

    // Reparse and verify that the ONLY syntax changes are the intended postconditions!
    verify_ast_only_added_ensures(src, &new_source, &planned)?;

    let mut applied_edits: Vec<AppliedFunctionEdit> = planned
        .into_iter()
        .map(|e| AppliedFunctionEdit {
            dependencies: deps_by_fn.remove(&e.fun_path).unwrap_or_default(),
            fun_path: e.fun_path,
            clauses_added: e.clauses,
        })
        .collect();
    applied_edits.sort_by(|a, b| a.fun_path.cmp(&b.fun_path));

    Ok(BatchRewriteResult { new_source, applied_edits, skipped_proposals })
}

/// Reparses `before` and `after` with `verus_syn`, checking that:
/// 1. `after` parses cleanly (including all `verus!` blocks).
/// 2. Every function in `after` matches `before` in identical count, order, and tokens once
///    `ensures` clauses are normalized.
/// 3. For each edited function, its new `ensures` expressions equal `[old_ensures..., added_clauses...]`,
///    and for unedited functions `ensures` is unchanged.
fn verify_ast_only_added_ensures(
    before: &str,
    after: &str,
    edits: &[TextEdit],
) -> Result<(), String> {
    let fns_before = collect_editable_fns(before)?;
    let fns_after = collect_editable_fns(after)?;

    if fns_before.len() != fns_after.len() {
        return Err(format!(
            "AST verification failed: function count changed ({} -> {})",
            fns_before.len(),
            fns_after.len()
        ));
    }

    let edits_by_ident: BTreeMap<(usize, usize), &TextEdit> =
        edits.iter().map(|e| (e.ident_bytes, e)).collect();

    for (fb, fa) in fns_before.iter().zip(fns_after.iter()) {
        if fb.name != fa.name || fb.enclosing != fa.enclosing {
            return Err(format!(
                "AST verification failed: function identity shifted (`{}` vs `{}`)",
                fb.name, fa.name
            ));
        }

        // Compare signatures with `ensures` erased!
        let mut sig_b = fb.sig.clone();
        let mut sig_a = fa.sig.clone();
        sig_b.spec.ensures = None;
        sig_a.spec.ensures = None;
        if sig_b.to_token_stream().to_string() != sig_a.to_token_stream().to_string() {
            return Err(format!(
                "AST verification failed: non-ensures signature tokens changed in `{}`",
                fb.name
            ));
        }

        let old_exprs: Vec<String> = fb
            .sig
            .spec
            .ensures
            .as_ref()
            .map(|e| e.exprs.exprs.iter().map(|x| x.to_token_stream().to_string()).collect())
            .unwrap_or_default();
        let new_exprs: Vec<String> = fa
            .sig
            .spec
            .ensures
            .as_ref()
            .map(|e| e.exprs.exprs.iter().map(|x| x.to_token_stream().to_string()).collect())
            .unwrap_or_default();

        if let Some(edit) = edits_by_ident.get(&fb.ident_bytes) {
            let mut expected = old_exprs;
            for c in &edit.clauses {
                let parsed: verus_syn::Expr = verus_syn::parse_str(c)
                    .map_err(|e| format!("AST verification failed parsing clause `{c}`: {e}"))?;
                expected.push(parsed.to_token_stream().to_string());
            }
            if new_exprs != expected {
                return Err(format!(
                    "AST verification failed: ensures mismatch in `{}`\nexpected: {:?}\ngot: {:?}",
                    fb.name, expected, new_exprs
                ));
            }
        } else if new_exprs != old_exprs {
            return Err(format!(
                "AST verification failed: unedited function `{}` had its ensures altered",
                fb.name
            ));
        }
    }

    // Also verify top-level file structure outside `verus!` blocks did not change.
    let mut file_before = verus_syn::parse_file(before).map_err(|e| e.to_string())?;
    let mut file_after = verus_syn::parse_file(after).map_err(|e| e.to_string())?;
    strip_verus_ensures_from_file(&mut file_before)?;
    strip_verus_ensures_from_file(&mut file_after)?;
    if file_before.to_token_stream().to_string() != file_after.to_token_stream().to_string() {
        return Err("AST verification failed: non-ensures tokens in file were modified".to_string());
    }

    Ok(())
}

fn strip_verus_ensures_from_file(file: &mut verus_syn::File) -> Result<(), String> {
    strip_verus_ensures_from_items(&mut file.items, false)
}

fn strip_verus_ensures_from_items(items: &mut [Item], inside_verus: bool) -> Result<(), String> {
    for item in items.iter_mut() {
        match item {
            Item::Macro(m) if !inside_verus && is_verus_macro_path(&m.mac.path) => {
                let mut parsed: VerusItems =
                    verus_syn::parse2(m.mac.tokens.clone()).map_err(|e| e.to_string())?;
                strip_verus_ensures_from_items(&mut parsed.items, true)?;
                let mut ts = proc_macro2::TokenStream::new();
                for it in &parsed.items {
                    it.to_tokens(&mut ts);
                }
                m.mac.tokens = ts;
            }
            Item::Fn(f) if inside_verus => {
                f.sig.spec.ensures = None;
            }
            Item::Mod(m) => {
                if let Some((_, sub)) = &mut m.content {
                    strip_verus_ensures_from_items(sub, inside_verus)?;
                }
            }
            Item::Impl(imp) if inside_verus && imp.trait_.is_none() => {
                for it in &mut imp.items {
                    if let ImplItem::Fn(f) = it {
                        f.sig.spec.ensures = None;
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schema::{JsonClause, JsonFieldStep, JsonSpan};

    fn mk_fn_report(
        file: &str,
        src: &str,
        needle: &str,
        name: &str,
        clauses: Vec<JsonClause>,
    ) -> AnalyzerFunctionReport {
        let pos = src.find(needle).expect("needle not found");
        AnalyzerFunctionReport {
            fun_path: format!("test::{name}"),
            def_path: Some(name.to_string()),
            item_name: name.to_string(),
            owning_module: Some("test".to_string()),
            span: Some(JsonSpan {
                file: file.to_string(),
                byte_start: pos as u32,
                byte_end: (pos + needle.len()) as u32,
                line_start: 1,
                col_start: 0,
                line_end: 1,
                col_end: 0,
                from_expansion: false,
                raw: String::new(),
            }),
            param_spellings: vec!["c".to_string()],
            status: "analyzed".to_string(),
            reason: None,
            reject_span: None,
            roots: vec![],
            existing_clauses: vec![],
            inferred_clauses: clauses.clone(),
            proposed_clauses: clauses,
            omissions: vec![],
            precision_notes: vec![],
            call_dependencies: vec![],
        }
    }

    fn clause_with_slot(
        param_idx: usize,
        param: &str,
        slot_fields: &[&str],
        ref_fields: &[&str],
    ) -> JsonClause {
        let slot_path: Vec<JsonFieldStep> = slot_fields
            .iter()
            .map(|f| JsonFieldStep {
                field: (*f).to_string(),
                is_tuple: f.chars().all(|c| c.is_ascii_digit()),
            })
            .collect();
        let referent_path: Vec<JsonFieldStep> = ref_fields
            .iter()
            .map(|f| JsonFieldStep {
                field: (*f).to_string(),
                is_tuple: f.chars().all(|c| c.is_ascii_digit()),
            })
            .collect();
        let mut slot_expr = param.to_string();
        for f in slot_fields {
            slot_expr.push('.');
            slot_expr.push_str(f);
        }
        let mut suffix = String::new();
        for f in ref_fields {
            suffix.push('.');
            suffix.push_str(f);
        }
        let rendered = if suffix.is_empty() {
            format!("*final({slot_expr}) == *old({slot_expr})")
        } else {
            format!("final({slot_expr}){suffix} == old({slot_expr}){suffix}")
        };
        JsonClause {
            param_idx,
            param_spelling: param.to_string(),
            slot_path,
            referent_path,
            rendered,
        }
    }

    fn clause(param_idx: usize, param: &str, ref_fields: &[&str]) -> JsonClause {
        clause_with_slot(param_idx, param, &[], ref_fields)
    }

    #[test]
    fn test_rewrite_with_existing_ensures_comments_unicode_and_decreases() {
        let src = r#"// Unicode comment: 帧条件推理 — αβγ
use vstd::prelude::*;
verus! {
    struct Ctx { a: u32, b: u32 }

    fn with_existing(c: &mut Ctx)
        requires c.a < 10,
        ensures
            final(c).a == old(c).a + 1, // keep this comment!
        decreases 0int,
    {
        c.a = c.a + 1;
    }

    fn no_ensures_before_returns(c: &mut Ctx) -> u32
        requires c.a < 10,
        returns c.a,
    {
        c.a
    }

    fn destructured_param((a, _): (&mut Ctx, u32)) {
        a.a = 1;
    }

    fn wildcard_param((_, _): (&mut Ctx, u32)) {}
}
"#;
        let f1 = mk_fn_report(
            "mem.rs",
            src,
            "fn with_existing(c: &mut Ctx)",
            "with_existing",
            vec![clause(0, "c", &["b"])],
        );
        let f2 = mk_fn_report(
            "mem.rs",
            src,
            "fn no_ensures_before_returns(c: &mut Ctx) -> u32",
            "no_ensures_before_returns",
            vec![clause(0, "c", &[])],
        );
        let f3 = mk_fn_report(
            "mem.rs",
            src,
            "fn destructured_param((a, _): (&mut Ctx, u32))",
            "destructured_param",
            vec![clause_with_slot(0, "%param", &["0"], &["b"])],
        );
        let f4 = mk_fn_report(
            "mem.rs",
            src,
            "fn wildcard_param((_, _): (&mut Ctx, u32))",
            "wildcard_param",
            vec![clause_with_slot(0, "%param", &["0"], &[])],
        );

        let res = apply_round_edits(src, Path::new("mem.rs"), 1, &[f1, f2, f3, f4]).unwrap();
        assert_eq!(res.applied_edits.len(), 3);
        assert_eq!(res.skipped_proposals.len(), 1);
        assert!(res.new_source.contains("// keep this comment!"));
        assert!(res.new_source.contains("final(c).b == old(c).b, /* > auto-derived */"));
        assert!(res.new_source.contains("*final(c) == *old(c), /* > auto-derived */"));
        assert!(res.new_source.contains("final(a).b == a.b, /* > auto-derived */"));
        // Check `ensures` was inserted BEFORE `returns`!
        let pos_ens = res.new_source.find("*final(c) == *old(c), /* > auto-derived */").unwrap();
        let pos_ret = res.new_source.find("returns c.a,").unwrap();
        assert!(pos_ens < pos_ret);

        // Second round appending after an existing `/* > auto-derived */` line must place the new
        // clause cleanly on the following line without splitting the comment.
        let f1_r2 = mk_fn_report(
            "mem.rs",
            &res.new_source,
            "fn with_existing(c: &mut Ctx)",
            "with_existing",
            vec![clause(0, "c", &["a"])],
        );
        let res2 = apply_round_edits(&res.new_source, Path::new("mem.rs"), 2, &[f1_r2]).unwrap();
        assert!(res2.new_source.contains(
            "final(c).b == old(c).b, /* > auto-derived */\n            final(c).a == old(c).a, /* > auto-derived */"
        ));
    }
}
