# Concrete sequence arguments of a nominal structure

The field in `struct box 'a {v:'a}` directly represents its type parameter.
`box (list int)` therefore denotes a box whose field is a list of integers.
`box (array int)` requires an array rather than a general list. A parameterless
type alias of a standard scalar sequence has the same meaning as the
sequence it denotes.

The case matrix exercises parameters, bindings, ascriptions, and function
results, with both direct sequence syntax and a monomorphic alias. It admits
an array at a list boundary, never the reverse, and rejects a different
fixed element type. Additional cases check a wrong nominal owner, a scalar
instead of a sequence, an empty literal, and the difference between a
returned list view and the original array.

```sh
node notes/verification/scalar-sequence-arguments/check.mjs cli /path/to/yuami
node notes/verification/scalar-sequence-arguments/check.mjs playground "$PWD"
cargo test -p yu-core --features syntax --test script_arrays concrete_nominal_sequence_arguments
cargo test -p yu-core --features syntax --test script_modules nominal_sequence_arguments
```

The CLI checks diagnostics and actual outputs. The Playground checks the same
source programs and a UTF-8 edit from an accepted array source to a rejected
list source, followed by restoration. The module test covers aliases from
another source file and renamed imports. The nested matrix checks exact
diagnostics and spans: the plain nested sequence rules reject a wrong
invariant element at a call, binding or ascription with
`Branch(Inconsistent)`, and at an annotated function result with
`InconsistentTypes`. The nominal paths use those same constraints and
retain the same erroneous expression. Accepted parameter and result
annotations also have their complete public function types checked.

The implementation is confined to fixed standard sequence towers with scalar leaves
in nonnested structures whose parameters all have direct field witnesses.
It preserves the original resolved annotation node to use the ordinary
sequence rules on the field. It does not extend generic applied aliases,
higher-kinded terms, open parameters, recursive/invariant layouts or
general nominal conversion. Nested sequence heads are part of the invariant element type; only the outer array-to-list view is permitted. The §6 relationship is the established resolved
constructor and invariant element boundary, not a new Lean theorem. In particular, `ArrayVariance.sequence_iff` compares the complete invariant element, not merely its final scalar leaf.
