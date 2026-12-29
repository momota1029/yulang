# Importing the minibatch trainer and drawing a row

A script that imports `std::bioc::minibatch` and prints `7` must not
depend on a later call supplying types. A regression rejected the import
with `InconsistentTypes` in `train_minibatches`, before the script ran.

The trainer obtains its matrix through `check_data data.numeric_view`.
The argument of `check_data` has nominal type `delayed_matrix`; the function
checks the dimensions, then returns that very argument. Giving the local
binding `m` that type makes the matrix available with its declared type both
when validating the state and when the nested draw callback reads `m.rows`.
The trainer still validates the seed, step count, batch size, matrix and
state in the original order. It does not copy the matrix or draw early.

For the resolved core in [§6 of the inference design](../../design/2026-12-15-unified-inference.md),
this uses an ordinary local annotation with the existing nominal Type,
not a conversion of a structural record. No inference rule or theorem
changes. In particular this avoids the unannotated inference failure at
this library site; it does not establish that every similar program can be
inferred or that the entire Rust checker corresponds to Lean.

## Reproduce

From the repository root:

```sh
python3 notes/verification/minibatch-import/check.py /absolute/path/to/yuami
cargo test -p yu-core --features syntax --test script_stats public_import_and_seeded_draw
node notes/verification/minibatch-import/check-playground.mjs "$PWD"
```

Use a CLI and Playground Wasm bundle built from the revision under test;
the standard library is bundled with them. The CLI runner checks and runs
both inputs in fresh directories with caches disabled. Optional
`--before /path/to/old/yuami --json report.json` records the old behavior
without using it as the pass criterion. The native and Playground checks
use the same public library and source fixtures.

The seeded input starts with centers 0 and 10 and draws one of the rows 1
and 2. With seed 41 the next seed is 689087, center 0 moves to 1, the
counts become [1, 0] and the step count becomes 1. The caller's state
still has both original centers, counts [0, 0] and step count 0. The
Playground also edits the seed to 42: the next seed becomes 705894 and
center 0 moves to 2. Restoring 41 must restore the initial output.

## Remaining inference gap

This ordinary program contains no matrix or standard-library import:

```yulang
struct box {x:int} with:
    our b.view = b
our identity(b:box) = b
our less (a,u) (b,v) = a < b
our keep(pick, b:box) =
    if less (0,0) (2,3): pick 0 else: pick 1
pub run x =
    my b = identity x.view
    my pick _ = b.x
    keep pick b
say: run (box {x:7})
```

On the previously working compiler it prints 7. The regressed compiler
rejects it with `InconsistentTypes`; changing just `my b` to `my b:box`
restores 7. The library edit does not modify the inference engine, so the
unannotated program is a separate compiler problem, not a passing test for
this fix or an intended rejection.
