# The text reference companion is not a type export

The standard `std::text::str::ref` is the companion for methods on
string references, not a type declaration (§8.5). An unused declaration
must not infer a fresh type in place of the nonexistent export:

```yuami
our unused(x: std::text::str::ref _ str) = x
say 3
```

Type checking rejects the leaf `::ref` before executing `say 3`. The
same written-name check applies inside a product or nested list and to
unused structure fields. The standard prelude and `std::control::var`
continue to export the canonical `ref`; a user-defined lexical module
called `std` keeps its own type declarations.

The export decision precedes inference; the resolved reference heads in
§6 are unchanged. This does not add a proof of general Rust source name
resolution, and does not change value or method lookup on the companion.

```sh
cargo test -p yu-core --features syntax,cps-experiment --test script_reference_annotations the_string_reference_companion_is_not_a_type_export
node notes/verification/reference-type-paths/check-playground.mjs .
```

The fixture compares ordinary checks, public types, execution, precise
UTF-8 diagnostic ranges, CPS within its existing subset, and Playground
using the same source programs. The lexical module control is checked
by the ordinary engine and Playground.
