# Enum payloads in written signatures

An enum declaration such as `enum token 'a = item 'a | none` commits its
parameter to kind Type: the payload of `item` is a value. A declaration
using both `token 'e` and `()->['e] int` for the same variable must
therefore fail before it is called (§4.2). This applies also to direct
structure fields, with their existing binder scopes. The diagnostic points to
both occurrences in source order. Arguments of a phantom parameter are not
evidence. For a compound payload, a variable occurrence counts only in a position
whose kind is determined (see below).

From the repository root, run
`python3 notes/verification/enum-payload-kinds/check.py /absolute/path/to/yulang`.
Add `--before /absolute/path/to/old-yulang --json report.json` to record the
paired observations. This checks both CLI entry points, known owners and
shadowing, module-local byte offsets, and lack of output before rejection.
After building the Playground, run
`node notes/verification/enum-payload-kinds/check-playground.mjs "$PWD"`
for single-source checks and edit/restore comparisons. The native regression
is `enum_payloads_witness_value_kinds_before_specialization`; the compound regression is
`compound_enum_fields_constrain_written_kinds_before_any_call`.

## Compound payloads

For `enum packet 'p = payload (list 'p) | empty`, a value of the
standard list type contains values, so the formal `'p` must have kind
`Type`. The signature `useit(x:packet 'e,f:()->['e] int)` is therefore
inconsistent even if `useit` is never called; replacing its element
variable with a distinct `'a` permits the call. Positional and named
fields contribute the same evidence. The declaration's own scope
determines what `list` means: a locally declared phantom enum of that
name does **not** witness an element kind. A structure of that name
whose field uses its formal in a function's effect row witnesses
`Row`, not `Type`.

The ordinary signature check follows visible fields and already
resolved nominal applications. Each formal of a given enum or structure
can gain each of the two kinds at most once; a recursive occurrence
propagates evidence but cannot create any. Opaque arguments, higher-kinded
application checks and runtime storage layouts keep their existing rules.
The [§6 constructor model](../../../lean/Yulang/TypeConstructors.lean)
checks application against given kinds and proves substitution preserves
them. It does not derive the kind evidence from Rust syntax; this
extension is checked by the native, CLI and Playground regressions above,
not a new Lean correspondence theorem.
