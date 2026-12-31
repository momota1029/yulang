# Bundled functions are not types

A type annotation names a type even if its function is never called (§§2.1, 4.1–4.2).
For example, `std::int::div` divides two integers, but
`our f(x:std::int::div)=7` must reject the written type. The same distinction applies
to `std::data::result::map`, which maps a function over a result. A locally authored
`std` may instead declare a type with that spelling; it is resolved in its own scope.

For the two standard modules `std::int` and `std::data::result`, type lookup uses
their bundled declarations to reject known public value bindings without a matching type.
A type declaration takes precedence in this test. An absent name is **not** evidence
of a missing type: some declarations come from the prelude or a companion. Expression
lookup, custom preludes, and unrelated namespaces retain their existing rules.
This check does not implement new applications or change which types can be executed.

From the repository root, run these checks with a built CLI and a built Playground:

    python3 notes/verification/bundled-value-type-names/check.py /path/to/yuami
    node notes/verification/bundled-value-type-names/check-playground.mjs "$PWD"

Both use the same cases. The CLI check also covers type errors in a loaded child file
and checks that CPS rejects at the same site before evaluating anything. The Playground
checks analysis, execution, and replacement/restoration of an annotation. For the
custom-prelude and deferred-lookup controls, run the Rust unit test
`partial_type_exports_do_not_close_the_module`.

In the unified design's §6 theorem, a successful source reference must have a
resolved declaration. The visibility and origin lemmas in
[`ModuleVisibility.lean`](../../../lean/Yulang/ModuleVisibility.lean) apply to the
catalog they are given. They neither extract this catalog from the bundled Rust syntax
trees nor establish end-to-end Rust correspondence; no new Lean theorem is claimed.
