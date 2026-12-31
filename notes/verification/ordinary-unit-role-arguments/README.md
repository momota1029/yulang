# Grouped single parameters of unary roles

For a unary role with an ordinary method argument of type `()`, an
implementation such as `our r.peek () = r` has a singleton, irrefutable
parameter pattern. The pattern binds no name; the method continues to
require one Unit value at the call boundary. Grouping and resolved Unit
type aliases do not change the domain. An ordinary binding such as
`our r.combine ((u)) = r+u` also uses the same binding and argument slot
as `our r.combine u = r+u`. Grouping must not erase a tuple separator,
alias, or annotation. Boolean literals and visible nullary constructors
are tests, not bindings. Constructor visibility is resolved in the
formal's defining module; a bare unary constructor spelling can still
bind a value. The same name-pattern checks apply to a single self-typed
argument in a role such as `our a.mix: 'a -> int`; instantiating the
receiver type does not make a Boolean or a visible nullary constructor
an irrefutable binding.

The fixture `crates/yu-core/tests/fixtures/ordinary-unit-role-argument.yu`
checks C-style and ML-style calls, a saved partially applied method,
grouping, the built-in and a declared alias of Unit, and receiver,
argument, and method-body effects in evaluation order, including a grouped integer binding. The negative
controls reject a non-Unit signature or argument, a function argument
with Unit input, missing or extra arguments, a tuple or alias pattern
outside this fragment, and an undeclared effect.

Run from the repository root:

```sh
cargo test -p yu-core --features syntax --test attached_impl ordinary_unit_role_arguments
cargo test -p yu-core --features syntax --test cli_input ordinary_unit_role_formals
cargo test -p yu-core --features syntax --test attached_impl self_role_arguments
cargo test -p yu-core --features syntax --test cli_input self_role_formals
cargo test -p yu-core --features syntax --test cps_runtime self_role_arguments
(cd web/playground && npm run build:wasm)
node notes/verification/ordinary-unit-role-arguments/check-playground.mjs "$PWD"
```

The WebAssembly fixture also checks public types, a failed edit against a
fresh compile, another successful edit, and restoration. The self-typed fixture checks both call spellings, literal/constructor
rejection, and the same checked execution in CPS. This is a local source
elaboration correction for grouped single binders and exact ordinary Unit
arguments, not support for arbitrary method parameter patterns, keyed role
arguments, projected-pair formals, receiver-name resolution, self-typed Unit
patterns, or annotations on binders.
The unified inference design connects the correction to the existing
singleton pattern and linked method application relations, not a new
Rust-to-Lean correspondence theorem.
