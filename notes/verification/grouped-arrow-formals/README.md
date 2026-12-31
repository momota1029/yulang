# Grouped callback parameter types

Sections 4.2 and 5.5 distinguish a value parameter's callback arrow from
a computation parameter's evaluation row. Parentheses around the entire
arrow do not change the endpoints or the callback's visibility. In
particular, these signatures denote the same parameter:

```yuami
act ask:
    our get: () -> int
pub local(h:(() -> [ask] int))=catch h(): ask::get(), k -> 2
my read()=ask::get()
say: catch local read:
    ask::get(), k -> 1
```

With the written grant, the inner handler captures the request and the
output is `2`; without `[ask]`, the outer handler captures it and the
output is `1`. The grouping cannot grant or remove a permission. The
same ungrouping must be applied before inference, ordinary closure
crossing and independent CPS parameter preparation. The original
inner arrow and row nodes are retained; tuple commas and a leading
computation row are not stripped.

The shared fixture checks the exact public scheme and output with
zero, one or two extra groups around each arrow. It also checks
numeric input/output conversion, local named and lambda formals,
the explicit empty and wildcard grants, and ordered output effects.
Wrong argument and return types must be rejected even in unused
functions; they must not be deferred to demand.

For §6 of the unified inference design this is a source elaboration
correction: the input is the same resolved domain and codomain and
the same visibility grant, so the existing
`Yulang.SignedCallback.call` and `Yulang.RustVisibility.selected_call`
apply at the ordinary arrow boundary with the same parameters.
The latter theorem requires a faithful resolved history; it does not
derive permissions from Rust's parser. No additional Lean theorem
or Rust-to-Lean source correspondence is claimed.

```sh
cargo test -p yu-core --features syntax,cps-experiment --test grouped_arrow_formals
(cd web/playground && npm run build:wasm)
node notes/verification/grouped-arrow-formals/check-playground.mjs "$PWD"
```

The second command and Playground probe check the same fixture,
and editing only the enclosing parentheses preserves the public type,
output and roots.
