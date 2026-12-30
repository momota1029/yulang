# Conditional record arguments

In `my g p=(use_int p.x,p.x+1)`, both reads of `x` use the same
converted argument. If `r.x` is a `uid` whose raw value is `7`, `s.x`
is the integer `2`, and the caller has a conversion from `uid` to `int`,
then `g (if true: r else: s)` returns `(8, 8)`. The false arm returns
`(3, 3)` with the same call boundary. The original `r.x` remains a `uid`.

The argument still determines whether the inferred read selects an
anonymous record or a declared structure (§4.3). For a direct conditional
whose two recorded producers already supply closed anonymous records
in the live graph, the type checker checks the ordinary record
conversion of each arm at the caller's boundary before joining their
converted types (§6.5). When the argument is returned, each arm retains
its other fields before the join; otherwise only the demanded fields
enter the converted type boundary. The same record witness establishes
that a parenthesized call supplies the record argument without omission.
A declared structure or a missing or incompatible field is not made
convertible by this rule. This route is limited to the exact live branch
pair of a unique read requirement with no write, identical closed field
sets and mandatory scalar fields. Unequal arm widths keep the ordinary
record-join path; the existing successful unequal-width call and
rejection of noncommon returned fields remain required. It does not recover branch identities through arbitrary aliases,
recurse through control-flow trees, or change conversion rules for
callbacks and invariant containers.

`Yulang.FieldArguments.exact` relates each argument before its component
conversions to the single value after those conversions. Applying the same
relation to each incoming record arm motivates the check; no new Lean
theorem or Rust-to-Lean correspondence is established here.

Run the independent acceptance/rejection and output matrix with

```sh
node notes/verification/direct-record-branch-casts/check.mjs cli /path/to/yuami
node notes/verification/direct-record-branch-casts/check.mjs playground .
```

The matrix includes both arms, literal and previously bound records,
different widths, a projected returned argument, declared-structure
controls (including open receivers), caller-local conversion rules, two
unchanged owner callback and captured-read controls, and Playground
edit/restoration. The added open mixed nominal/anonymous receiver is
rejected with `Unknown("x")`; the integrated baseline and initial
candidate produced that same diagnostic before this fixture was updated.
