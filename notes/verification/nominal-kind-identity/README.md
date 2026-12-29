# Nominal constructor kinds and declaration identity

Section 4.2 assigns kinds to the parameters of a type declaration. A module
may declare a structure with the same spelling as a different structure in
its enclosing scope; its parameter kinds must not change those of the
other declaration.

```yulang
mod owner:
    pub struct box 'f 'a {v:'f 'a}
struct box 'a {v:'a}
our f(x:box int)=x.v
say: f (box {v:7})
```

This prints `7`. In contrast, `owner::box int int` in a written signature
must be rejected for the first `int`: the first parameter of that
constructor requires a kind `Type -> Type`. The valid application is
`owner::box list int`.

The CLI probe checks these cases and the qualified, imported and internal
forms, including a separate source file for the module. It compares full
public types and execution of unchanged controls, and checks the diagnostic
span and absence of output for rejected inputs. Qualified and imported higher
applications must expose the actual public type, not an ellipsis. A called
higher structure reads its list field and prints `[7]`. The Playground probe uses
actual Wasm and compares fresh and edited sources, including restoration and
UTF-8 byte positions.

```sh
python3 notes/verification/nominal-kind-identity/check.py candidate-yulang --before base-yulang --json report.json
node notes/verification/nominal-kind-identity/check-playground.mjs "$PWD"
```

The structure kind registry uses the same nominal declaration identity as
shape registration. This supplies the declaration-specific environment
required by `TypeConstructors.infer` in the resolved core; it does not prove
all source-level lexical resolution, constructor instantiation, or Rust-to-Lean
correspondence.

The other written-signature probes also assert the four recovered linked
interfaces. Their successful flat counterparts have precisely these resolved
types, with the module name added to the constructor. The former baseline
had an ellipsis for these interfaces; the new exact type expectations do
not alter the fixed census or any existing official expectation.
