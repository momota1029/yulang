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
