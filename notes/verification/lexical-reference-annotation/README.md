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
