# Kind scopes in structure fields

A declaration parameter has the same kind in every field. In
`struct bad 'e {v:'e,run:()->['e] int}`, the value field requires `'e`
to have kind Type, whereas the callback row requires Row. This declaration
must be rejected even if nothing constructs a value of the structure.

Section 4.6 quantifies an undeclared field variable separately for each
field. Consequently `struct good {v:'e -> 'e,run:()->['e] int}` is valid:
the two fields use different variables with the same spelling. Within a
single field both uses still denote one variable. The same distinction
applies when another parameter is a higher constructor.

The resolved §6 kind environment used by `TypeConstructors.infer` gives
one kind to each parameter. The source checks address how a structure
field gets that environment, not a Rust-to-Lean correspondence theorem.
They do not add general higher-kinded inference for other declarations.

Run the CLI probe against a release executable and the editor probe against
the checkout containing the freshly built Playground Wasm package:

```sh
python3 notes/verification/structure-field-kinds/check.py /path/to/yulang --before /path/to/base-yulang --json /tmp/field-kinds.json
node notes/verification/structure-field-kinds/check-playground.mjs "$PWD"
```
