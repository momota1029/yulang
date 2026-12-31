# Directly constructed nested structural tags

A case on a direct construction such as `:outer (:inner true)` can
match the same sequence of structural tags and then test its original
leaf. The fixture `crates/yu-core/tests/fixtures/nested-tag-case.yu`
checks evaluation once, ordered guards, Boolean coverage, an omitted or
explicit Unit payload, and binding the original scalar, record, list,
nominal or Unit value without a scalar conversion. Plain binders can also
reopen an `any` value without strengthening its public type.

The focused native tests and actual Playground WebAssembly check use the
same fixture and preserve the public type and printed evaluation order.
The Playground check changes a complete Boolean case to a guarded,
nonexhaustive case and restores it. Standalone tests also reject
nonexhaustive Unit coverage and a dormant ill-typed body.

From the repository root:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test script_surface directly_nested_tag
cargo test -p yu-core --features syntax,cps-experiment --test cps_runtime directly_nested_tag_cases_keep_their_leaf_on_both_machines
cargo test -p yu-core --features syntax,cps-experiment --test cli_input directly_nested_tag_cases_use_the_same_leaf_domain
(cd web/playground && npm run build:wasm)
node notes/verification/direct-nested-tag-cases/check-playground.mjs "$PWD"
```

The supported route is limited to directly known tag chains, final
Unit or scalar tests, or plain leaf binders, with the ordinary depth
bound. General structural variant row inference, foreign nested tags,
intermediate whole-value aliases, and arbitrary leaf destructuring are
not established. The corresponding scoped matching, coverage and binding
relations are documented in the unified inference design; no new
Rust-to-Lean theorem is claimed.
