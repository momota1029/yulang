# Lexical reference type annotations

The implicit prelude name `ref` does not override a user-defined nominal
type with the same name or an explicit import of that type (§2.4, §4.6).

    struct ref 'e 'a { own: 'a }
    my $s = "x"
    my actual: ref _ str = &s
    say: actual.get()

This cannot use the standard reference annotation path. The declaration
in the source has its own type identity. A valid fully applied local
nominal annotation, for example `ref int str`, uses its own fields.
The actual standard declaration remains available through
`std::prelude::ref`, `std::control::var::ref`, or a resolved import alias.

The source annotation reader checks established lexical type identity
before using the builtin reference constructor. The ordinary nominal
type check remains responsible for the annotation; unsupported mixed
generic argument shapes are not newly elaborated. Scoped declaration
resolution and nominal owner checks in the §6 core are the relevant
properties; this does not establish a new correspondence theorem
between the Rust source and Lean.

The native lexical, CLI and Playground regression tests distinguish the
local and imported declarations from the real standard reference.
Run the paired CLI probe from the repository root:

    python3 notes/verification/lexical-reference-annotation/check.py "$candidate" --before "$base"

## The sequence type inside a reference

The same identity check applies inside the reference. For example:

```yuami
struct list 'a {v:'a}
pub read(r:ref _ (list int)) = r.get()
my $xs = [7]
say: read &xs
```

Here the annotation names the declared structure, not the standard sequence.
Reading `[7]` would give a sequence to a caller expecting that structure.
Use `std::data::list::list int` to name the standard list in this scope.
A declaration in a different module has no effect unless it is brought
into scope. A monomorphic alias is resolved in the scope where it was
declared.

The reference-center reader resolves every sequence head in place,
including heads inside another sequence. This does not implement arbitrary
nominal reference-center annotations: when a call demands an unsupported
center it is rejected just as it would be if the structure were named
`widget`. An unused declaration with an unsupported center can remain
deferred: the public type is unavailable (`…` in the CLI, null in the
Playground), whether it reads a field or tries to index the contents.
Such declarations are not fully typed successes. In contrast an unused
reference to a qualified standard sequence still has its inferred scheme.
The change does not forbid constructing the local structure or using its
own fields.
`ReferenceCenters.exact_iff` and `nested_iff` apply to already resolved
sequence heads; they establish invariance, not a correspondence between
the Rust name resolver and the Lean model.

The checker, native run and Playground use the same fixture for
diagnostic ranges, public types and printed output:

```sh
cargo test -p yu-core --features syntax --test script_reference_annotations a_sequence_center_uses_its_lexical_declaration
node notes/verification/lexical-reference-annotation/check-centers.mjs cli /path/to/yuami
node notes/verification/lexical-reference-annotation/check-centers.mjs playground "$PWD"
```

## Scalar leaves and generic nominal payloads

A reference into a tuple or a sequence must retain the resolved scalar
identity as well. In this example the annotation names a structure in
scope, not the builtin integer, so reading the stored pair cannot satisfy
it:

```yuami
struct int {v:bool}
pub read(r:ref _ (int,bool))=r.get()
my $x=(7,true)
say: read &x
```

The same check applies to a local reference, a return annotation and a
scalar leaf inside a nested sequence. A scalar alias remains transparent;
for example `type count=int` works when the written `int` denotes the
builtin. A shadow in an unrelated module does not change the declaration
site of an imported alias. The compiler rejects an unsupported nominal
center rather than assigning it a scalar runtime representation. This
is not general support for mutable nominal payloads.

The parameterized enum constructor uses the same resolved scalar check
and the resolved standard list declaration. A local `enum int` cannot
stand in for the builtin integer field of a payload, and a local
`struct list 'a` cannot stand in for the recursive sequence field of an
enum. An actual standard list may be written `std::data::list::list`;
the qualification does not change its recursive invariant parameter.
The resolved standard array remains a different representation, and
this check does not introduce a new array payload feature or a cast.

An open collection field in a generic structure must likewise resolve
its standard head at each nesting level. For example, with a declared
`struct list 'a {v:'a}`, a `bag 'a {items:list 'a}` cannot accept the
ordinary list `[7]` as its `items` value. Bare standard list and array
fields, nested combinations, and qualified standard list fields retain
the same types and values. Some valid authored types named `list` or
`array` are still unsupported through the general nominal field path;
this change prevents the incorrect builtin interpretation, not general
support for all such nominal applications.

`ReferenceCenters.exact_iff` and `nested_iff` describe equality of
resolved reference centers. `NominalConstructions.plan_retains_constructor`
and `plan_retains_original_sites` retain the already resolved constructor
and parameter sites. These are the properties respected by the checker;
source-to-kernel correspondence, including full nominal payload support,
is not proved by these changes.

`lexical-type-centers.json` exercises the same contracts in native and
Playground checking, including real aliases, lexical parent versus
unrelated caller scope, recursive standard constructors, and unsupported
nominal centers. Run `cargo test -p yu-core --features syntax --test
script_lexical_type_centers` and the CLI/Playground `check-centers.mjs`
commands above. Rejection checks include diagnostic cause and byte span;
positive checks include complete public types and emitted values.

## Open nominal and dense formals

An applied nominal type retains its declaration even if named
`list`, `array`, `vec`, or `mat`. For example, a generic field in
`struct bag 'a {items:list 'a}` may contain a locally declared
`struct list 'a {v:'a}`, not an ordinary sequence.

The checked open numeric annotation preserves the original vector or
matrix operand, including the matrix's row packet. A vector and a
matrix with unknown element centers cannot be supplied by an ordinary
list or by each other. The shared-element graph still rejects
incompatible fixed numeric centers. These are resolved nominal and
sequence constructor checks of §6, not a proof of general Rust source
correspondence. General callback annotations and all nominal enum
payloads are not established by this correction.

`lexical-nominal-and-dense.json` uses the actual declaration identity
and matrix/vector distinction in type and execution checks. Focused
CLI and Playground checks can select that fixture by name:
`node notes/verification/lexical-reference-annotation/check-centers.mjs cli /path/to/yuami lexical-nominal-and-dense`.
