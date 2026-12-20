/// Minimal, deterministic unified diff generator (3 lines of context).
pub fn unified_diff(old_label: &str, new_label: &str, old_text: &str, new_text: &str) -> String {
    if old_text == new_text {
        return String::new();
    }

    let old_lines: Vec<&str> = old_text.lines().collect();
    let new_lines: Vec<&str> = new_text.lines().collect();

    // Classic LCS dynamic programming table (sufficient for single-file Verus sources).
    let n = old_lines.len();
    let m = new_lines.len();
    let mut dp = vec![vec![0u32; m + 1]; n + 1];
    for i in (0..n).rev() {
        for j in (0..m).rev() {
            if old_lines[i] == new_lines[j] {
                dp[i][j] = dp[i + 1][j + 1] + 1;
            } else {
                dp[i][j] = dp[i + 1][j].max(dp[i][j + 1]);
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Op {
        Eq(usize, usize),
        Del(usize),
        Ins(usize),
    }

    let mut ops = Vec::new();
    let (mut i, mut j) = (0, 0);
    while i < n && j < m {
        if old_lines[i] == new_lines[j] {
            ops.push(Op::Eq(i, j));
            i += 1;
            j += 1;
        } else if dp[i + 1][j] >= dp[i][j + 1] {
            ops.push(Op::Del(i));
            i += 1;
        } else {
            ops.push(Op::Ins(j));
            j += 1;
        }
    }
    while i < n {
        ops.push(Op::Del(i));
        i += 1;
    }
    while j < m {
        ops.push(Op::Ins(j));
        j += 1;
    }

    // Group changes into hunks with 3 lines of context.
    let ctx = 3usize;
    let changed_indices: Vec<usize> = ops
        .iter()
        .enumerate()
        .filter_map(|(k, op)| if matches!(op, Op::Eq(..)) { None } else { Some(k) })
        .collect();
    if changed_indices.is_empty() {
        return String::new();
    }

    let mut hunks: Vec<(usize, usize)> = Vec::new();
    let mut h_start = changed_indices[0].saturating_sub(ctx);
    let mut h_end = (changed_indices[0] + ctx + 1).min(ops.len());
    for &idx in &changed_indices[1..] {
        let s = idx.saturating_sub(ctx);
        let e = (idx + ctx + 1).min(ops.len());
        if s <= h_end {
            h_end = h_end.max(e);
        } else {
            hunks.push((h_start, h_end));
            h_start = s;
            h_end = e;
        }
    }
    hunks.push((h_start, h_end));

    let mut out = String::new();
    out.push_str(&format!("--- {}\n+++ {}\n", old_label, new_label));

    for (start, end) in hunks {
        let mut old_start = None;
        let mut new_start = None;
        let mut old_count = 0usize;
        let mut new_count = 0usize;

        for &op in &ops[start..end] {
            match op {
                Op::Eq(oi, nj) => {
                    old_start.get_or_insert(oi + 1);
                    new_start.get_or_insert(nj + 1);
                    old_count += 1;
                    new_count += 1;
                }
                Op::Del(oi) => {
                    old_start.get_or_insert(oi + 1);
                    old_count += 1;
                }
                Op::Ins(nj) => {
                    new_start.get_or_insert(nj + 1);
                    new_count += 1;
                }
            }
        }
        let os = old_start.unwrap_or(1);
        let ns = new_start.unwrap_or(1);
        out.push_str(&format!("@@ -{},{} +{},{} @@\n", os, old_count, ns, new_count));
        for &op in &ops[start..end] {
            match op {
                Op::Eq(oi, _) => {
                    out.push(' ');
                    out.push_str(old_lines[oi]);
                    out.push('\n');
                }
                Op::Del(oi) => {
                    out.push('-');
                    out.push_str(old_lines[oi]);
                    out.push('\n');
                }
                Op::Ins(nj) => {
                    out.push('+');
                    out.push_str(new_lines[nj]);
                    out.push('\n');
                }
            }
        }
    }

    out
}
