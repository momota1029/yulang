# Written kinds in an ordinary callable signature

Section 4.2 requires one kind for each type variable of a declaration. A
variable cannot simultaneously have kind `Type` (a value position) and
`Row` (a direct effect row variable), even if the declaration is never
called.

```yulang
our f(x:'e,y:()->['e] int)=7
say 3
```

The declaration must be rejected at the second `'e`, with the first site
included in the kind diagnostic, before printing anything. Replacing
the first variable with `'a` removes the conflict.

Run the CLI checks with two release binaries and the incremental browser
checks with the actual built Wasm package:

```sh
python3 notes/verification/ordinary-signature-kinds/check.py candidate-yulang --before base-yulang --json report.json
node notes/verification/ordinary-signature-kinds/check-playground.mjs "$PWD"
```

The CLI probe checks entry and imported declarations, both type inspection
and execution, output suppression and exact source spans. Its legal
controls compare the full displayed types and run output against the
baseline. The cases check outgoing row variables and preserve the existing unsupported incoming-arrow diagnostic. They also preserve first-field-wins for hidden duplicate record fields (§4.3), lexical shadowing of standard list, and distinct stored arrow annotations in ordinary local bindings.
The existing missing-name diagnostic is kept.

The Playground check compares an edited document with a freshly compiled
one and then restores the initial text. Its non-ASCII prefix ensures
reported positions are UTF-8 byte offsets.

This checks the explicit local kind requirement used by §6. In
[TypeConstructors](../../../lean/Yulang/TypeConstructors.lean) the constructors
of `Kind` distinguish value and row, and
[CommonEffectMixedKinds](../../../lean/Yulang/CommonEffectMixedKinds.lean)
relates resolved occurrences to their required kind. The Rust check
uses these necessary conditions at direct value and row positions; it
does not generalize over all nominal or alias arguments or identify a
new Rust-to-Lean correspondence. For the resolved standard `ref`, its first
argument requires `Row` and its element requires `Type`. Shadowing nominal
types do not inherit those requirements from their spelling. A partially
applied higher constructor is not a value witness.
Separate callable scopes and independently quantified structure fields
remain independent. Module-level standalone value bindings and positional local value-binding leaves are not newly checked; a simple local value annotation is checked on its own, not merged with the RHS lambda signature.

## Unused structure formals

In `struct spare 'h 'a {v:'a}`, no field type mentions `'h`. Section 4.2
therefore fixes that formal's kind to `Type`. The following unused
function must still be rejected at the second `'e`:

```yuami
struct spare 'h 'a {v:'a}
our hold(x:spare 'e int, f:()->['e] int)=7
say 3
```

Replacing the first `'e` with `(list int)` makes the example print `3`.
A parameter mentioned inside an arrow, row, or other field type is not
classified as unused. In particular, `struct wrap 'h 'a {v:'h 'a}` can
still take the higher-kinded `list` as its first argument. The check uses
the resolved structure declaration, even for a renamed import. It follows
existing value and row observations inside the unused slot, without
changing stored-field layout, general alias elaboration or enum handling.

In the §6 kernel, [nominal interval admission](../../../lean/Yulang/CommonRecursiveNominalIntervalAdmission.lean)
uses each resolved parameter's kind: a value parameter cannot admit a row
argument. `admit_exact` characterizes well-formed endpoints;
`compile_exact` requires both endpoints to be well formed as well as the
declared constraints to hold. These theorems start from resolved endpoints;
they do not prove that the surface checker computes the registry or tracks
source variables correctly. The tests above check the source obligation,
not a new Lean theorem.

## Used structure parameters

In `struct rowbox 'r {f:()->['r] int}`, the row in the stored function
witnesses `Row` for the parameter. If another structure stores a
`rowbox 's`, its parameter `'s` must therefore be a row as well.
Conversely, storing a `list 's` requires `Type`. These facts follow
the resolved structure, including through a renamed import. A
`Type` actual can itself be compound: observing `box (rowbox 'e)` for
`struct box 'b {v:'b}` witnesses `Row`, not `Type`, for `'e`.

Only visible fields contribute witnesses, and only declared parameters
carry them out of a field. An unused parameter still defaults to `Type`
under §4.2; a parameter mentioned only in an opaque position is not
unused. A cycle of nominal applications propagates a witnessed kind but
does not create one. This check neither assigns a complete kind to every
parameter nor changes higher-kinded or alias elaboration. As above, the
§6 kernel takes resolved kinds as input, not this source analysis.

Pass `--nominal` to the CLI probe to run just these used-parameter cases.
