//! Example 5: Loops with explicit invariants vs. Verus's loop-havoc boundary.
//!
//! - `loop_direct_field`: direct field mutation in a `while` loop is tracked directly by
//!   Verus's `sst_vars.rs` havoc, so the inferred postcondition verifies with zero loop invariants.
//! - `loop_call_with_invariant`: calling a helper on the whole `&mut Ctx` inside a loop
//!   verifies cleanly once the loop carries its frame `invariant`.
//!
//! By contrast, calling `helper(c)` inside a loop *without* a loop invariant yields a sound
//! postcondition that stock Verus cannot discharge automatically (see `report/design-and-evaluation.md`
//! and `driver/tests/e2e.rs` for the unverified diagnostic test and loop-invariant extension plan).

use vstd::prelude::*;

verus! {

struct Stats {
    count: u32,
    limit: u32,
}

struct Ctx {
    left: Stats,
    right: Stats,
    dirty: bool,
}

fn bump_left_count(c: &mut Ctx) {
    c.left.count = 1;
}

fn loop_direct_field(c: &mut Ctx, n: u32) {
    let mut i: u32 = 0;
    while i < n
        decreases n - i,
    {
        c.left.count = i;
        i = i + 1;
    }
}

fn loop_call_with_invariant(c: &mut Ctx, n: u32) {
    let mut i: u32 = 0;
    while i < n
        invariant
            c.left.limit == old(c).left.limit,
            c.right == old(c).right,
            c.dirty == old(c).dirty,
        decreases n - i,
    {
        bump_left_count(c);
        i = i + 1;
    }
}

fn client(c: &mut Ctx, n: u32) {
    let lim = c.left.limit;
    loop_direct_field(c, n);
    loop_call_with_invariant(c, n);
    assert(c.left.limit == lim);
}

fn main() {}

} // verus!
