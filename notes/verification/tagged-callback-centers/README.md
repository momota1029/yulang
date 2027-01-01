# Tagged callback argument centers

A written sequence head must resolve to the installed sequence declaration
before an annotation grants access to the effects of a callback inside a
structural tag. A local nominal declaration of the same name does not
denote the installed sequence. The ordinary checker and CPS lowering
resolve the original annotation in its defining scope. Retaining that
scope does not change the executable module namespace.

The test uses a neutral nominal declaration as a rejection control, so
changing only its spelling to `list` or `array` cannot create a sequence
permission. In the installed sequences, a callback that explicitly
permits `ask` is handled at the inner handler; an implicit row protects it
until the outer handler. A qualified standard head and a definition whose
caller's scope contains a different declaration must preserve that contract.

Run the native regression and the two actual entry points after building:

```sh
cargo test --locked -p yu-core --features syntax,cps-experiment --test script_lexical_tagged_callbacks
node notes/verification/tagged-callback-centers/check.mjs cli target/release/yulang
node notes/verification/tagged-callback-centers/check.mjs playground .
```

The declaration identity and invariant argument center in the unified
inference design §6 apply before the callback permission. These checks
exercise the resolved cases; they do not establish the general nominal
callback payload or Rust-to-Lean correspondence.
