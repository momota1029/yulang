# Boolean literals in role receiver headers

The receiver position in an implementation introduces an irrefutable
binding for the method's declared input (§3b.1, §6.1). Boolean literals
are tests, not new binding names. In particular, an integer receiver
cannot bind `true`, and a Boolean receiver cannot select one Boolean
value by giving its name as a header. Both unary and keyed roles must
reject these forms before type checking the body or selecting a direct
field projection. This applies even when an implementation is never
called.

```yuami
role Read 'r 'k:
    type item
    our r.peek: 'k -> item
impl Read int int:
    type item = int
    our true.peek u = 42
say: (7).peek(3)
```

The header is rejected at `true` with `Unsupported(IdentifierPattern)`;
the script produces no output. The source checker uses the same
receiver-name validation for unary and keyed method declarations.
Ordinary named receivers, including a receiver whose declared type is
Boolean, still bind the entire input. The visibility of nullary
constructor names at the receiver position has not been changed.

[`ScopedCasePatterns.run`](../../../lean/Yulang/ScopedCasePatterns.lean)
distinguishes `.bind name` (which succeeds for every value) from
`.literal expected` (which can miss). The established
[`MethodArguments.linked_application`](../../../lean/Yulang/MethodArguments.lean)
uses already-resolved receiver and additional input slots; these
positions and dictionary selection are unchanged. This check prevents
sending a Boolean literal header through the name-binding fragment of
the lowering. It does not add a source-to-Lean correspondence theorem
or implement refutable method receiver patterns.

The shared cases cover computed keyed implementations, direct field
projection, a Boolean receiver domain, and the unary control. They
exercise both Boolean literals and dormant implementations. Native
verification compares structured diagnostics and their UTF-8 byte
ranges, public type text and values across the checker, the ordinary
machine, CPS and CLI. The Playground verification uses the same cases
and verifies that a rejected edit reports the error rather than stale output,
then restores the last successful program.

```sh
cargo test -p yu-core --features syntax,cps-experiment --test role_receiver_patterns
(cd web/playground && npm run build:wasm)
node notes/verification/role-receiver-patterns/check-playground.mjs "$PWD"
```
