//! Example 1: Multi-round interprocedural frame propagation & structured patterns.
//!
//! - `tick -> relay -> outer -> client` demonstrates contract-based propagation across
//!   3 call hops (including passing `&mut c.stats` wrapped inside a by-value `Handle`).
//!   Without frame inference, `client`'s `assert(c.stats.limit == n)` fails in stock Verus.
//!   After `frame-annotate`, all functions converge and verify with stock Verus (`0 errors`).
//! - `pattern` exercises a tuple-valued block, a struct holding a nested tuple of `&mut`,
//!   destructuring, and a tuple match.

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
    pair: (&'a mut Stats, bool),
}

fn tick(h: Handle<'_>) {
    h.pair.0.count = 1;
}

fn relay(c: &mut Ctx) {
    tick(Handle { pair: (&mut c.stats, false) });
}

fn outer(c: &mut Ctx) {
    relay(c);
}

fn client(c: &mut Ctx) {
    let n = c.stats.limit;
    outer(c);
    assert(c.stats.limit == n);
}

fn pattern(c: &mut Ctx, other: &mut Stats, b: bool) {
    let bundle = {
        let h = Handle { pair: (&mut c.stats, b) };
        (h, other)
    };
    let (Handle { pair: (s, flag) }, t) = bundle;
    match (s, t, flag) {
        (x, _, true) => {
            x.count = 1;
        }
        (_, y, false) => {
            y.limit = 2;
        }
    }
}

fn main() {}

} // verus!
