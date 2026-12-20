//! Example 4: Eligibility rejections, contract filtering, and uneditable sites.
//!
//! Every forbidden function below is rejected as a whole (0 new clauses even for easy
//! parameters), while eligible functions in the same file still receive verified frames:
//! - `&mut &mut T`, body-only `&mut Handle`, `&mut Option<&mut T>`
//! - Returning `&mut T` or an aggregate `(u32, &mut T)`
//! - Calling an exec function that returns `&mut T` (used or discarded)
//! - Storing `&mut T` inside an enum (`Option`), array (`[&mut T; 2]`), or `Box`
//! - Ignoring cross-slot equalities and conditional `ensures` on callees
//! - Accepting reversed equalities (`old == final`) and parent-level facts
//! - Skipping uneditable destructured parameter patterns without leaking them to callers

use vstd::prelude::*;

verus! {

struct Stats {
    count: u32,
    limit: u32,
}

struct Ctx {
    stats: Stats,
    dirty: bool,
}

struct Handle<'a> {
    r: &'a mut Stats,
}

// Rejected: `&mut &mut Stats` parameter (whole function gets 0 clauses, even for `c`).
fn rej_nested_mut_param(pp: &mut &mut Stats, c: &mut Ctx) {
    pp.count = 1;
    c.dirty = true;
}

// Rejected: body-only `&mut Handle` triggers nested-mutable-reference rule.
fn rej_body_mut_handle(c: &mut Ctx, other: &mut Stats) {
    let mut h = Handle { r: &mut c.stats };
    let hr: &mut Handle<'_> = &mut h;
    hr.r.count = 1;
    other.count = 1;
}

// Rejected: `&mut Option<&mut Stats>`.
fn rej_mut_option_mut(opt: &mut Option<&mut Stats>, other: &mut Stats) {
    let _ = opt;
    other.count = 1;
}

// Rejected: return type contains `&mut`.
fn rej_ret_mut<'a>(c: &'a mut Ctx) -> &'a mut Stats {
    &mut c.stats
}

// Rejected: aggregated return containing `&mut`.
fn rej_ret_tuple<'a>(c: &'a mut Ctx) -> (u32, &'a mut Stats) {
    (1, &mut c.stats)
}

// Rejected: caller receives returned `&mut`.
fn rej_caller_uses_ret(c: &mut Ctx, other: &mut Stats) {
    let s = rej_ret_mut(c);
    s.count = 1;
    other.count = 1;
}

// Rejected: caller discards returned `&mut`.
fn rej_caller_discards_ret(c: &mut Ctx, other: &mut Stats) {
    let _ = rej_ret_mut(c);
    other.count = 1;
}

// Rejected: `&mut` stored inside enum (`Option`).
fn rej_enum_mut_slot(c: &mut Ctx) {
    let opt = Some(&mut c.stats);
    if let Some(s) = opt {
        s.count = 1;
    }
}

// Rejected: `&mut` stored inside array.
fn rej_array_mut_slot(a: &mut Stats, b: &mut Stats) {
    let arr = [a, b];
    arr[0].count = 1;
}

// Rejected: `&mut` stored inside `Box`.
fn rej_box_mut_slot(c: &mut Ctx) {
    let _b = Box::new(&mut c.stats);
}

// External contract with cross-slot equality and conditional ensures: both ignored!
#[verifier::external_body]
fn tricky_callee(pair: (&mut Stats, &mut Stats), b: bool)
    ensures
        final(pair.0).limit == old(pair.1).limit,
        b ==> final(pair.0).count == old(pair.0).count,
{
    unimplemented!()
}

fn caller_ignores_tricky(a: &mut Stats, b: &mut Stats, other: &mut Stats, flag: bool) {
    tricky_callee((a, b), flag);
    other.count = 1;
}

// External contract with reversed equality and parent-level fact: both recognized!
#[verifier::external_body]
fn parent_fact_callee(c: &mut Ctx)
    ensures
        old(c).stats == final(c).stats,
{
    unimplemented!()
}

fn caller_uses_parent_fact(c: &mut Ctx) {
    parent_fact_callee(c);
}

// Uneditable parameter pattern: cannot name `(a, _)` in signature -> skipped cleanly,
// and `caller_of_uneditable` does NOT receive any leaked fact from it.
fn uneditable_destructured((a, _): (&mut Stats, bool)) {
    a.count = 1;
}

fn caller_of_uneditable(c: &mut Ctx) {
    uneditable_destructured((&mut c.stats, false));
}

fn client_ok(c: &mut Ctx) {
    let lim = c.stats.limit;
    caller_uses_parent_fact(c);
    assert(c.stats.limit == lim);
}

fn main() {}

} // verus!
