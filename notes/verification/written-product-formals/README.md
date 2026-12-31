# Totality in written product function arguments

A function parameter must match every value admitted by its written type,
including when the declaration is unused (§2.1, §3.4, §3b.3, §3b.5, §4.2).

```yuami
pub f((0,x):(int,int)) = x
say 2
```

The argument `(1,2)` belongs to the declared domain but cannot match the
pattern. Likewise, a record with `a:1` cannot match the argument
`({a:0}: {a:int})`. The preflight reports `RefutableParameter` at the
literal in either case, independently of invocation.

Each component of a written product must supply evidence of inhabitance.
The check descends through closed positional products using either their
written types or complete component annotations. A required record field
is checked against its declared type by its label, not by declaration
order. The other fields, including names bound in shorthand and omitted
required fields, must also have inhabited written types. In each case,
resolved scalar or Unit leaves provide witnesses; the first refutable
leaf is reported only once the complete product's inhabitance is known.
For example, an unmatched required `never` field does not give a record
an inhabited domain. Record aliases retain their defining source and
lexical scopes for their field types; pattern names remain in the caller's scope.
An opened constructor named `true` is not a builtin Boolean literal, even
when the written field type came from an alias in another module. Aliases
and transparent grouping do not change totality.
The structural alias resolver rejects cycles and limits expanded record
size. The preflight also bounds its combined written-domain traversal,
deferring when it cannot establish the witness within that budget.

The preflight defers inferred or unresolved components, `never`, nominal
domains, optional/open records, repeated field declarations, defaults,
spreads, overlapping annotations and product alternatives to their existing
pattern typing. It does not change the optional/default rules, ordinary
case matching, and the totality of valid product binders.

In the resolved §6 kernel,
`Yulang.ScopedCasePatterns.TotalTyping.pair` composes total positional
components and `TotalTyping.field` requires a required field in the input
type and a total child pattern at that field's type.
`TotalTyping.matches` (in `lean/Yulang/ScopedCaseTotal.lean`) proves that
such a resolved, typed pattern matches every value of its input type.
The check enforces the same necessary totality condition at the written
source boundary, without adding a kernel rule or claiming that general
Rust source resolution corresponds to that kernel.

The lexical fixture covers both imported and qualified record aliases,
with the declaration and pattern scopes interchanged. Normal CLI and
Playground execute the accepted controls; the experimental CPS frontend
also checks their source but its inline-module runtime can report
`OutsideSubset(Unsupported(ModDeclaration))`. Such a result is not a
successful CPS execution.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax,cps-experiment --test written_product_formals
(cd web/playground && npm run build:wasm)
node notes/verification/written-product-formals/check-playground.mjs "$PWD"
```
