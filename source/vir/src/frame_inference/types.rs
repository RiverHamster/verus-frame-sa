use crate::ast::{
    CtorPrintStyle, Datatype, DatatypeTransparency, Dt, Ident, Mode, Path, Primitive, Typ,
    TypDecoration, TypX, Visibility,
};
use crate::ast_util::{path_as_friendly_rust_name, undecorate_typ};
use crate::def::{positional_field_ident, prefix_tuple_variant};
use crate::sst_util::subst_typ_for_datatype;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::Arc;

/// One field or tuple projection step.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FieldStep {
    pub datatype: Dt,
    pub variant: Ident,
    pub field: Ident,
    pub is_tuple: bool,
}

impl FieldStep {
    pub fn tuple_step(arity: usize, idx: usize) -> Self {
        Self {
            datatype: Dt::Tuple(arity),
            variant: prefix_tuple_variant(arity),
            field: positional_field_ident(idx),
            is_tuple: true,
        }
    }

    pub fn field_display(&self) -> String {
        self.field.to_string()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContainsMut {
    No,
    Yes,
    Unknown,
}

impl ContainsMut {
    pub fn may_contain_mut(self) -> bool {
        !matches!(self, ContainsMut::No)
    }
}

/// Structural key for memoizing instantiated `Typ` queries (ignoring `ImplPaths`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum TypKey {
    Primitive(String),
    MutRef(Box<TypKey>),
    Decorate(TypDecoration, Box<TypKey>),
    Boxed(Box<TypKey>),
    Datatype(Dt, Vec<TypKey>),
    PrimApp(Primitive, Vec<TypKey>),
    SpecFn(Vec<TypKey>, Box<TypKey>),
    AnonymousClosure(Vec<TypKey>, Box<TypKey>, usize),
    FnDef(String, Vec<TypKey>),
    Dyn(Path, Vec<TypKey>),
    Opaque(Path, Vec<TypKey>),
    TypParam(Ident),
    Projection(Path, Ident, Vec<TypKey>),
    PointeeMetadata(Box<TypKey>),
}

fn typ_to_key(typ: &Typ) -> TypKey {
    match &**typ {
        TypX::Bool => TypKey::Primitive("bool".to_string()),
        TypX::Int(r) => TypKey::Primitive(format!("int:{:?}", r)),
        TypX::Real => TypKey::Primitive("real".to_string()),
        TypX::Float(bits) => TypKey::Primitive(format!("float:{}", bits)),
        TypX::TypeId => TypKey::Primitive("type_id".to_string()),
        TypX::ConstInt(n) => TypKey::Primitive(format!("cint:{}", n)),
        TypX::ConstBool(b) => TypKey::Primitive(format!("cbool:{}", b)),
        TypX::Air(t) => TypKey::Primitive(format!("air:{:?}", t)),
        TypX::MutRef(inner) => TypKey::MutRef(Box::new(typ_to_key(inner))),
        TypX::Decorate(dec, _, inner) => TypKey::Decorate(*dec, Box::new(typ_to_key(inner))),
        TypX::Boxed(inner) => TypKey::Boxed(Box::new(typ_to_key(inner))),
        TypX::Datatype(dt, args, _) => {
            TypKey::Datatype(dt.clone(), args.iter().map(typ_to_key).collect())
        }
        TypX::Primitive(prim, args) => {
            TypKey::PrimApp(*prim, args.iter().map(typ_to_key).collect())
        }
        TypX::SpecFn(args, ret) => {
            TypKey::SpecFn(args.iter().map(typ_to_key).collect(), Box::new(typ_to_key(ret)))
        }
        TypX::AnonymousClosure(args, ret, _, id) => TypKey::AnonymousClosure(
            args.iter().map(typ_to_key).collect(),
            Box::new(typ_to_key(ret)),
            *id,
        ),
        TypX::FnDef(fun, args, _) => TypKey::FnDef(
            path_as_friendly_rust_name(&fun.path),
            args.iter().map(typ_to_key).collect(),
        ),
        TypX::Dyn(p, args, _) => TypKey::Dyn(p.clone(), args.iter().map(typ_to_key).collect()),
        TypX::Opaque { def_path, args } => {
            TypKey::Opaque(def_path.clone(), args.iter().map(typ_to_key).collect())
        }
        TypX::TypParam(id) => TypKey::TypParam(id.clone()),
        TypX::Projection { trait_typ_args, trait_path, name } => TypKey::Projection(
            trait_path.clone(),
            name.clone(),
            trait_typ_args.iter().map(typ_to_key).collect(),
        ),
        TypX::PointeeMetadata(inner) => TypKey::PointeeMetadata(Box::new(typ_to_key(inner))),
    }
}

/// Known standard-library / vstd external-body datatypes whose `contains_mut`
/// depends purely on their type arguments (they have no hidden lifetime `&mut` fields).
fn is_known_transparent_args_opaque(path: &Path) -> bool {
    let name = path_as_friendly_rust_name(path);
    matches!(
        name.as_str(),
        "alloc::alloc::Global"
            | "alloc::vec::Vec"
            | "alloc::string::String"
            | "alloc::collections::vec_deque::VecDeque"
            | "alloc::collections::btree::map::BTreeMap"
            | "alloc::collections::btree::set::BTreeSet"
            | "alloc::collections::binary_heap::BinaryHeap"
            | "std::collections::hash::map::HashMap"
            | "std::collections::hash::set::HashSet"
            | "vstd::seq::Seq"
            | "vstd::set::Set"
            | "vstd::map::Map"
            | "vstd::multiset::Multiset"
            | "vstd::iset::ISet"
            | "vstd::imap::IMap"
            | "vstd::hash_map::HashMapWithView"
            | "vstd::hash_set::HashSetWithView"
            | "vstd::string::StrSlice"
            | "core::time::Duration"
            | "core::marker::PhantomData"
            | "core::ops::range::Range"
            | "core::ops::range::RangeInclusive"
            | "core::ops::range::RangeFrom"
            | "core::ops::range::RangeTo"
            | "core::ops::range::RangeToInclusive"
            | "core::ops::range::RangeFull"
    ) || name.starts_with("core::num::nonzero::")
        || is_interior_mut_path_name(&name)
}

pub fn is_interior_mut_path_name(name: &str) -> bool {
    name.starts_with("vstd::cell::")
        || name.starts_with("vstd::rwlock::")
        || name.starts_with("vstd::atomic::")
        || name.starts_with("vstd::atomic_ghost::")
        || name.starts_with("core::cell::")
        || name.starts_with("core::sync::atomic::")
        || name.starts_with("std::sync::")
}

/// Maximum number of distinct instantiated types explored in a single reachability query
/// before falling back conservatively to `Unknown`.
const MAX_EXPLORED_TYPES: usize = 512;

pub struct TypeClassifier<'a> {
    datatypes: &'a HashMap<Path, Datatype>,
    recursive_dts: HashSet<Path>,
    contains_mut_cache: HashMap<TypKey, ContainsMut>,
    forbidden_cache: HashMap<TypKey, Option<String>>,
    interior_mut_cache: HashMap<TypKey, bool>,
}

impl<'a> TypeClassifier<'a> {
    pub fn new(datatypes: &'a HashMap<Path, Datatype>) -> Self {
        let recursive_dts = compute_recursive_datatypes(datatypes);
        Self {
            datatypes,
            recursive_dts,
            contains_mut_cache: HashMap::new(),
            forbidden_cache: HashMap::new(),
            interior_mut_cache: HashMap::new(),
        }
    }

    pub fn datatypes(&self) -> &'a HashMap<Path, Datatype> {
        self.datatypes
    }

    pub fn is_recursive_datatype(&self, path: &Path) -> bool {
        self.recursive_dts.contains(path)
    }

    /// Returns whether `typ` itself is directly an interior-mutability type (e.g. `PCell`, `UnsafeCell`).
    pub fn is_direct_interior_mut(&self, typ: &Typ) -> bool {
        match &*undecorate_typ(typ) {
            TypX::Datatype(Dt::Path(p), _, _) => {
                is_interior_mut_path_name(&path_as_friendly_rust_name(p))
            }
            _ => false,
        }
    }

    /// Returns whether `typ` is or transitively contains an interior-mutability type.
    pub fn contains_interior_mut(&mut self, typ: &Typ) -> bool {
        let root_key = typ_to_key(typ);
        if let Some(&cached) = self.interior_mut_cache.get(&root_key) {
            return cached;
        }
        let mut visited: HashSet<TypKey> = HashSet::new();
        let mut queue: VecDeque<Typ> = VecDeque::new();
        visited.insert(root_key.clone());
        queue.push_back(typ.clone());
        let mut found = false;

        while let Some(cur) = queue.pop_front() {
            if visited.len() > MAX_EXPLORED_TYPES {
                break;
            }
            if self.is_direct_interior_mut(&cur) {
                found = true;
                break;
            }
            for child in self.direct_child_types(&cur, true) {
                let k = typ_to_key(&child);
                if visited.insert(k) {
                    queue.push_back(child);
                }
            }
        }
        self.interior_mut_cache.insert(root_key, found);
        found
    }

    /// Returns whether `typ` can carry any `&mut` at any depth.
    ///
    /// Uses a cycle-safe finite reachability pass over instantiated types:
    /// back edges alone do not prove presence or absence of `&mut`, and
    /// unknowns/opaque types propagate conservatively.
    pub fn contains_mut(&mut self, typ: &Typ) -> ContainsMut {
        let root_key = typ_to_key(typ);
        if let Some(&cached) = self.contains_mut_cache.get(&root_key) {
            return cached;
        }

        // BFS over reachable instantiated types.
        // In this graph, `root` can reach `&mut` iff some reachable node is immediately `Yes` or `Unknown`.
        // Cycles among `No` nodes never produce `Yes` or `Unknown`, so BFS reachability computes
        // the exact least fixed point while remaining cycle-safe!
        let mut visited: HashSet<TypKey> = HashSet::new();
        let mut queue: VecDeque<(TypKey, Typ)> = VecDeque::new();
        visited.insert(root_key.clone());
        queue.push_back((root_key.clone(), typ.clone()));

        let mut saw_unknown = false;

        while let Some((k, cur)) = queue.pop_front() {
            if let Some(&cached) = self.contains_mut_cache.get(&k) {
                match cached {
                    ContainsMut::Yes => {
                        self.contains_mut_cache.insert(root_key, ContainsMut::Yes);
                        return ContainsMut::Yes;
                    }
                    ContainsMut::Unknown => {
                        saw_unknown = true;
                        continue;
                    }
                    ContainsMut::No => continue,
                }
            }

            if visited.len() > MAX_EXPLORED_TYPES {
                saw_unknown = true;
                break;
            }

            match self.classify_node_immediate(&cur) {
                ImmediateMut::Yes => {
                    self.contains_mut_cache.insert(root_key, ContainsMut::Yes);
                    return ContainsMut::Yes;
                }
                ImmediateMut::Unknown => {
                    saw_unknown = true;
                }
                ImmediateMut::Children(children) => {
                    for child in children {
                        let ck = typ_to_key(&child);
                        if visited.insert(ck.clone()) {
                            queue.push_back((ck, child));
                        }
                    }
                }
            }
        }

        let res = if saw_unknown { ContainsMut::Unknown } else { ContainsMut::No };
        self.contains_mut_cache.insert(root_key, res);
        res
    }

    /// Searches for any occurrence of `&mut U` reachable from `typ` where `contains_mut(U)` is not `No`.
    /// Independent of path truncation: deeply nested forbidden references still trigger rejection.
    pub fn forbidden(&mut self, typ: &Typ) -> Option<String> {
        let root_key = typ_to_key(typ);
        if let Some(cached) = self.forbidden_cache.get(&root_key) {
            return cached.clone();
        }

        let mut visited: HashSet<TypKey> = HashSet::new();
        let mut queue: VecDeque<Typ> = VecDeque::new();
        visited.insert(root_key.clone());
        queue.push_back(typ.clone());

        let mut result: Option<String> = None;

        while let Some(cur) = queue.pop_front() {
            if visited.len() > MAX_EXPLORED_TYPES {
                result = Some(
                    "type expansion limit reached while checking nested mutable references"
                        .to_string(),
                );
                break;
            }

            match &*cur {
                TypX::MutRef(inner) => {
                    match self.contains_mut(inner) {
                        ContainsMut::Yes => {
                            result = Some(format!(
                                "forbidden nested mutable reference inside `&mut {}`",
                                crate::ast_util::typ_to_diagnostic_str(inner)
                            ));
                            break;
                        }
                        ContainsMut::Unknown => {
                            result = Some(format!(
                                "cannot prove referent of `&mut {}` is free of mutable references",
                                crate::ast_util::typ_to_diagnostic_str(inner)
                            ));
                            break;
                        }
                        ContainsMut::No => {
                            // `inner` has no `&mut` at any depth, so no nested `&mut` can exist under it.
                        }
                    }
                }
                _ => {
                    for child in self.direct_child_types(&cur, false) {
                        let ck = typ_to_key(&child);
                        if visited.insert(ck) {
                            queue.push_back(child);
                        }
                    }
                }
            }
        }

        self.forbidden_cache.insert(root_key, result.clone());
        result
    }

    fn classify_node_immediate(&self, typ: &Typ) -> ImmediateMut {
        match &**typ {
            TypX::MutRef(_) => ImmediateMut::Yes,

            TypX::Bool
            | TypX::Int(_)
            | TypX::Real
            | TypX::Float(_)
            | TypX::SpecFn(..)
            | TypX::FnDef(..)
            | TypX::PointeeMetadata(..)
            | TypX::TypeId
            | TypX::ConstInt(..)
            | TypX::ConstBool(..)
            | TypX::Air(..) => ImmediateMut::Children(vec![]),

            TypX::TypParam(_)
            | TypX::Opaque { .. }
            | TypX::Dyn(..)
            | TypX::Projection { .. } => ImmediateMut::Unknown,

            TypX::AnonymousClosure(args, ret, ..) => {
                // Closures may capture arbitrary environment types not visible in their signature.
                let _ = (args, ret);
                ImmediateMut::Unknown
            }

            TypX::Boxed(inner) => ImmediateMut::Children(vec![inner.clone()]),

            TypX::Decorate(dec, dec_arg, inner) => {
                let mut children = vec![inner.clone()];
                if let Some(arg) = dec_arg {
                    children.push(arg.allocator_typ.clone());
                }
                match dec {
                    TypDecoration::Never => ImmediateMut::Children(vec![]),
                    _ => ImmediateMut::Children(children),
                }
            }

            TypX::Primitive(prim, args) => match prim {
                Primitive::Global | Primitive::StrSlice => ImmediateMut::Children(vec![]),
                Primitive::Array | Primitive::Slice | Primitive::Ptr => {
                    ImmediateMut::Children(args.iter().cloned().collect())
                }
            },

            TypX::Datatype(Dt::Tuple(_), args, _) => {
                ImmediateMut::Children(args.iter().cloned().collect())
            }

            TypX::Datatype(Dt::Path(path), args, _) => match self.datatypes.get(path) {
                None => {
                    if is_known_transparent_args_opaque(path) {
                        ImmediateMut::Children(args.iter().cloned().collect())
                    } else {
                        ImmediateMut::Unknown
                    }
                }
                Some(dt) => match &dt.x.transparency {
                    DatatypeTransparency::Never => {
                        if is_known_transparent_args_opaque(path) {
                            ImmediateMut::Children(args.iter().cloned().collect())
                        } else {
                            ImmediateMut::Unknown
                        }
                    }
                    DatatypeTransparency::WhenVisible(_) => {
                        let mut children: Vec<Typ> = args.iter().cloned().collect();
                        for variant in dt.x.variants.iter() {
                            for field in variant.fields.iter() {
                                let inst = if dt.x.typ_params.len() == args.len() {
                                    subst_typ_for_datatype(&dt.x.typ_params, args, &field.a.0)
                                } else {
                                    field.a.0.clone()
                                };
                                children.push(inst);
                            }
                        }
                        ImmediateMut::Children(children)
                    }
                },
            },
        }
    }

    fn direct_child_types(&self, typ: &Typ, include_mut_ref_inner: bool) -> Vec<Typ> {
        match &**typ {
            TypX::MutRef(inner) => {
                if include_mut_ref_inner {
                    vec![inner.clone()]
                } else {
                    vec![]
                }
            }
            TypX::Boxed(inner) => vec![inner.clone()],
            TypX::Decorate(dec, dec_arg, inner) => {
                if matches!(dec, TypDecoration::Never) {
                    return vec![];
                }
                let mut v = vec![inner.clone()];
                if let Some(arg) = dec_arg {
                    v.push(arg.allocator_typ.clone());
                }
                v
            }
            TypX::Primitive(_, args) => args.iter().cloned().collect(),
            TypX::Datatype(Dt::Tuple(_), args, _) => args.iter().cloned().collect(),
            TypX::Datatype(Dt::Path(path), args, _) => {
                let mut v: Vec<Typ> = args.iter().cloned().collect();
                if let Some(dt) = self.datatypes.get(path) {
                    if matches!(dt.x.transparency, DatatypeTransparency::WhenVisible(_)) {
                        for variant in dt.x.variants.iter() {
                            for field in variant.fields.iter() {
                                let inst = if dt.x.typ_params.len() == args.len() {
                                    subst_typ_for_datatype(&dt.x.typ_params, args, &field.a.0)
                                } else {
                                    field.a.0.clone()
                                };
                                v.push(inst);
                            }
                        }
                    }
                }
                v
            }
            TypX::SpecFn(args, ret) | TypX::AnonymousClosure(args, ret, ..) => {
                let mut v: Vec<Typ> = args.iter().cloned().collect();
                v.push(ret.clone());
                v
            }
            TypX::FnDef(_, args, _)
            | TypX::Dyn(_, args, _)
            | TypX::Opaque { args, .. }
            | TypX::Projection { trait_typ_args: args, .. } => args.iter().cloned().collect(),
            TypX::PointeeMetadata(inner) => vec![inner.clone()],
            TypX::Bool
            | TypX::Int(_)
            | TypX::Real
            | TypX::Float(_)
            | TypX::TypeId
            | TypX::ConstInt(_)
            | TypX::ConstBool(_)
            | TypX::Air(_)
            | TypX::TypParam(_) => vec![],
        }
    }

    /// Unwrap `Box` / `Boxed` decorations when projecting through owned data.
    pub fn unwrap_owned_box<'b>(&self, typ: &'b Typ) -> &'b Typ {
        let mut cur = typ;
        loop {
            match &**cur {
                TypX::Decorate(TypDecoration::Box, _, inner) | TypX::Boxed(inner) => {
                    cur = inner;
                }
                _ => return cur,
            }
        }
    }

    /// If `typ` is a transparent single-variant non-union struct or a tuple, return its
    /// instantiated fields in deterministic order.
    ///
    /// When `unwrap_box` is true, `Box<S>` is unwrapped to `S` (allowed for ordinary data
    /// projections inside referents, NOT for pointer slots!).
    pub fn single_variant_fields(
        &self,
        typ: &Typ,
        unwrap_box: bool,
    ) -> Option<Vec<(FieldStep, Typ, Mode, Visibility)>> {
        let effective = if unwrap_box { self.unwrap_owned_box(typ) } else { typ };
        match &**effective {
            TypX::Datatype(Dt::Tuple(n), args, _) => {
                let mut out = Vec::with_capacity(*n);
                for (i, arg) in args.iter().enumerate() {
                    out.push((
                        FieldStep::tuple_step(*n, i),
                        arg.clone(),
                        Mode::Exec,
                        Visibility { restricted_to: None },
                    ));
                }
                Some(out)
            }
            TypX::Datatype(Dt::Path(path), args, _) => {
                let dt = self.datatypes.get(path)?;
                if !matches!(dt.x.transparency, DatatypeTransparency::WhenVisible(_)) {
                    return None;
                }
                if dt.x.variants.len() != 1 {
                    // Enum or multi-field union
                    return None;
                }
                let variant = &dt.x.variants[0];
                // Detect 1-field native union: in rust_to_vir_adts, union variants are named
                // after their single field, whereas struct variants are named after the struct
                // (unless a struct happens to have a single field with the exact same name as the
                // struct; check `VariantCheck::Union` on projections as well).
                let is_tuple_style =
                    matches!(variant.ctor_style, CtorPrintStyle::Tuple | CtorPrintStyle::Parens);
                let mut out = Vec::with_capacity(variant.fields.len());
                for f in variant.fields.iter() {
                    let inst = if dt.x.typ_params.len() == args.len() {
                        subst_typ_for_datatype(&dt.x.typ_params, args, &f.a.0)
                    } else {
                        f.a.0.clone()
                    };
                    let step = FieldStep {
                        datatype: Dt::Path(path.clone()),
                        variant: variant.name.clone(),
                        field: f.name.clone(),
                        is_tuple: is_tuple_style,
                    };
                    out.push((step, inst, f.a.1, f.a.2.clone()));
                }
                Some(out)
            }
            _ => None,
        }
    }

    /// Look up the instantiated type of a specific `FieldStep` starting from `parent_typ`.
    pub fn field_type(
        &self,
        parent_typ: &Typ,
        step: &FieldStep,
        unwrap_box: bool,
    ) -> Option<(Typ, Mode, Visibility)> {
        let fields = self.single_variant_fields(parent_typ, unwrap_box)?;
        for (fstep, ftyp, fmode, fvis) in fields {
            if fstep.field == step.field && fstep.datatype == step.datatype {
                return Some((ftyp, fmode, fvis));
            }
        }
        None
    }

    /// Checks whether `typ` is transparent (its fields can be legally projected in spec/ensures)
    /// at the given visibility scope (`func.x.visibility.restricted_to`, where `None` means `pub`).
    pub fn is_transparent_at(&self, typ: &Typ, vis_scope: &Option<Path>) -> bool {
        let effective = self.unwrap_owned_box(typ);
        match &**effective {
            TypX::Datatype(Dt::Tuple(_), _, _) => true,
            TypX::Datatype(Dt::Path(path), _, _) => match self.datatypes.get(path) {
                Some(dt) => match &dt.x.transparency {
                    DatatypeTransparency::Never => false,
                    DatatypeTransparency::WhenVisible(vis) => {
                        crate::ast_util::is_visible_to_opt(vis, vis_scope)
                    }
                },
                None => false,
            },
            _ => false,
        }
    }

    /// Return the named datatype `Path` of `typ` after unwrapping owned `Box` / `Boxed`, if any.
    pub fn named_datatype_path(&self, typ: &Typ) -> Option<Path> {
        match &**self.unwrap_owned_box(typ) {
            TypX::Datatype(Dt::Path(p), _, _) => Some(p.clone()),
            _ => None,
        }
    }
}

enum ImmediateMut {
    Yes,
    Unknown,
    Children(Vec<Typ>),
}

/// Computes the set of named datatype `Path`s that participate in a cycle in the datatype
/// field dependency graph (directly or mutually recursive).
fn compute_recursive_datatypes(datatypes: &HashMap<Path, Datatype>) -> HashSet<Path> {
    // Build adjacency list: path -> referenced named datatype paths in any variant field.
    let mut adj: BTreeMap<Path, BTreeSet<Path>> = BTreeMap::new();
    for (path, dt) in datatypes.iter() {
        let entry = adj.entry(path.clone()).or_default();
        if matches!(dt.x.transparency, DatatypeTransparency::WhenVisible(_)) {
            for variant in dt.x.variants.iter() {
                for field in variant.fields.iter() {
                    collect_dt_paths(&field.a.0, entry);
                }
            }
        }
    }

    // A datatype `p` is recursive iff `p` can reach `p` via >= 1 edge.
    let mut recursive = HashSet::new();
    for start in adj.keys() {
        let mut visited: HashSet<Path> = HashSet::new();
        let mut stack: Vec<Path> = Vec::new();
        if let Some(neighbors) = adj.get(start) {
            for n in neighbors {
                if visited.insert(n.clone()) {
                    stack.push(n.clone());
                }
            }
        }
        while let Some(cur) = stack.pop() {
            if &cur == start {
                recursive.insert(start.clone());
                break;
            }
            if let Some(neighbors) = adj.get(&cur) {
                for n in neighbors {
                    if visited.insert(n.clone()) {
                        stack.push(n.clone());
                    }
                }
            }
        }
    }
    recursive
}

fn collect_dt_paths(typ: &Typ, out: &mut BTreeSet<Path>) {
    match &**typ {
        TypX::Datatype(Dt::Path(p), args, _) => {
            out.insert(p.clone());
            for a in args.iter() {
                collect_dt_paths(a, out);
            }
        }
        TypX::Datatype(Dt::Tuple(_), args, _) | TypX::Primitive(_, args) => {
            for a in args.iter() {
                collect_dt_paths(a, out);
            }
        }
        TypX::Decorate(_, dec_arg, inner) => {
            collect_dt_paths(inner, out);
            if let Some(arg) = dec_arg {
                collect_dt_paths(&arg.allocator_typ, out);
            }
        }
        TypX::Boxed(inner) | TypX::MutRef(inner) | TypX::PointeeMetadata(inner) => {
            collect_dt_paths(inner, out);
        }
        TypX::SpecFn(args, ret) | TypX::AnonymousClosure(args, ret, ..) => {
            for a in args.iter() {
                collect_dt_paths(a, out);
            }
            collect_dt_paths(ret, out);
        }
        TypX::FnDef(_, args, _)
        | TypX::Dyn(_, args, _)
        | TypX::Opaque { args, .. }
        | TypX::Projection { trait_typ_args: args, .. } => {
            for a in args.iter() {
                collect_dt_paths(a, out);
            }
        }
        TypX::Bool
        | TypX::Int(_)
        | TypX::Real
        | TypX::Float(_)
        | TypX::TypeId
        | TypX::ConstInt(_)
        | TypX::ConstBool(_)
        | TypX::Air(_)
        | TypX::TypParam(_) => {}
    }
}

/// Convenience helper for creating a `Typ` representing `()`.
pub fn unit_typ() -> Typ {
    Arc::new(TypX::Datatype(Dt::Tuple(0), Arc::new(vec![]), Arc::new(vec![])))
}

/// Checks if `typ` is the unit type `()`.
pub fn is_unit_typ(typ: &Typ) -> bool {
    matches!(&*undecorate_typ(typ), TypX::Datatype(Dt::Tuple(0), _, _))
}
