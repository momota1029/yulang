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
