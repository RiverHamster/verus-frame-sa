//! Example 2: Borrows, strong updates, swaps, patterns, early returns, and methods.
//!
//! Demonstrates intraprocedural points-to precision verified end-to-end by stock Verus+Z3:
//! - Chained borrows (`&mut c.left` -> `&mut s.count`)
//! - Strong-update pointer rebinding (`r = &mut c.right`) without erasing earlier writes
//! - Component-wise tuple join across branches (`if b { (a, c) } else { (d, c) }`)
//! - Swapping incoming `&mut` tuple slots (`pair = (pair.1, pair.0)`)
//! - Match ergonomics (`&mut` struct pattern), guarded match arms (preserving guard effects),
//!   and or-patterns joining distinct mutable origins
//! - Early returns and inherent `impl` methods (`&mut self`)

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

impl Ctx {
    fn reset_left_count(&mut self) {
        self.left.count = 0;
    }

    fn reset_and_mark(&mut self) {
        self.reset_left_count();
        self.dirty = true;
    }
}

fn update_chained(c: &mut Ctx) {
    let s = &mut c.left;
    let x = &mut s.count;
    *x = 1;
}

fn rebind_strong_update(c: &mut Ctx) {
    let mut r = &mut c.left;
    r.count = 1;
    r = &mut c.right;
    r.limit = 2;
}

fn cond_tuple_join(c: &mut Ctx, other: &mut Stats, b: bool) {
    let (x, y) = if b {
        (&mut c.left, &mut c.right)
    } else {
        (other, &mut c.right)
    };
    x.count = 1;
    let _ = y.limit;
}

fn swap_incoming_slots<'a>(mut pair: (&'a mut Stats, &'a mut Stats)) {
    pair = (pair.1, pair.0);
    pair.0.count = 1;
}

fn match_ergonomics_and_guard(c: &mut Ctx, tag: u32) {
    match &mut c.left {
        Stats { count, .. } => {
            *count = 1;
        }
    }
    match tag {
        0 if { c.dirty = true; false } => {
            c.left.limit = 9;
        }
        0 => {
            c.left.count = 2;
        }
        _ => {
            c.right.count = 3;
        }
    }
}

fn match_or_distinct_origins(c: &mut Ctx, flag: bool) {
    match (flag, &mut c.left, &mut c.right) {
        (true, x, y) | (false, y, x) => {
            x.count = 1;
            let _ = y.limit;
        }
    }
}

fn early_return(c: &mut Ctx, b: bool) {
    if b {
        c.left.count = 1;
        return;
    }
    c.dirty = true;
}

fn caller_proof(c: &mut Ctx) {
    let left_lim = c.left.limit;
    let right_cnt = c.right.count;
    rebind_strong_update(c);
    assert(c.left.limit == left_lim);
    assert(c.right.count == right_cnt);

    c.reset_and_mark();
    assert(c.left.limit == left_lim);
    assert(c.right.count == right_cnt);
}

fn main() {}

} // verus!
