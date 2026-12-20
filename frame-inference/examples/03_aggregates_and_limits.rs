//! Example 3: Aggregates, recursion cutoff, arrays, `Vec`, `Box`, `PCell`, and loops.
//!
//! Demonstrates finite path rules and safe omissions verified by stock Verus+Z3:
//! - Nested tuples `((u32, u32), u32)` descend through both `Tuple(2)` levels (no false cycle)
//! - Owned `Box<Stats>` fields project cleanly (`final(c).boxed.limit == old(c).boxed.limit`)
//! - Array index writes collapse to the containing array while preserving siblings
//! - `Vec::push` invalidates only the vector field while preserving sibling fields
//! - Owned recursive `Node` preserves `val` when mutating `next`, and `next` when mutating `val`
//! - `PCell<u32>` is omitted from inferred frames (cell identity != cell contents), while siblings
//!   still receive frames
//! - Direct field writes inside a `while` loop verify automatically without loop invariants

use vstd::cell::pcell::PCell;
use vstd::prelude::*;

verus! {

struct Stats {
    count: u32,
    limit: u32,
}

struct BoxCtx {
    boxed: Box<Stats>,
    flag: bool,
}

struct ArrCtx {
    arr: [u32; 4],
    limit: u32,
}

struct VecCtx {
    items: Vec<u32>,
    limit: u32,
}

struct Node {
    val: u32,
    next: Option<Box<Node>>,
}

struct CellCtx {
    cell: PCell<u32>,
    count: u32,
    limit: u32,
}

enum ModeTag {
    Count(u32),
    Flag(bool),
}

struct EnumCtx {
    tag: ModeTag,
    limit: u32,
}

fn nested_tuple_write(t: &mut ((u32, u32), u32)) {
    t.0.0 = 1;
}

fn box_field_write(c: &mut BoxCtx) {
    c.boxed.count = 1;
}

fn array_element_write(c: &mut ArrCtx, i: usize)
    requires
        i < 4,
{
    c.arr[i] = 7;
}

fn vec_push_preserves_sibling(c: &mut VecCtx) {
    c.items.push(1);
}

fn recursive_update_val(n: &mut Node) {
    n.val = 5;
}

fn recursive_update_next(n: &mut Node) {
    if let Some(child) = &mut n.next {
        child.val = 5;
    }
}

fn enum_match_preserves_sibling(c: &mut EnumCtx) {
    match &mut c.tag {
        ModeTag::Count(x) => {
            *x = 10;
        }
        ModeTag::Flag(_) => {}
    }
}

fn cell_omitted_sibling_preserved(c: &mut CellCtx) {
    c.count = 1;
}

fn loop_direct_field_write(c: &mut BoxCtx, n: u32) {
    let mut i: u32 = 0;
    while i < n
        decreases n - i,
    {
        c.boxed.count = i;
        i = i + 1;
    }
}

fn caller_checks(t: &mut ((u32, u32), u32), a: &mut ArrCtx, n: &mut Node, b: &mut BoxCtx) {
    let t01 = t.0.1;
    let t1 = t.1;
    nested_tuple_write(t);
    assert(t.0.1 == t01 && t.1 == t1);

    let alim = a.limit;
    array_element_write(a, 2);
    assert(a.limit == alim);

    let nval = n.val;
    recursive_update_next(n);
    assert(n.val == nval);

    let blim = b.boxed.limit;
    loop_direct_field_write(b, 5);
    assert(b.boxed.limit == blim);
}

fn main() {}

} // verus!
