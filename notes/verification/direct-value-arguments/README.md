# Direct value parameters in ordinary type annotations

In `struct box 'a {v:'a}` the parameter is the type of a field.
A dormant declaration using `box missing_type` or a cast to
`box (missing_type int)` cannot turn that name into an inference hole.
Also, one variable in an ordinary signature cannot serve both as the
argument of this box and as an effect row.

From the repository root, run:

    python3 notes/verification/direct-value-arguments/check.py /path/to/yulang --before /path/to/baseline --json observations.json
    node notes/verification/direct-value-arguments/check-playground.mjs "$PWD"

The first command exercises check and execution at the entry and in a
linked file. The second uses a built Playground Wasm package to compare
fresh input, a UTF-8 edit and restoration. The Rust module tests also
exercise a renamed physical-module import and a called field projection.

Only a saturated application of the resolved structure with a positively
identified direct field parameter supplies this witness. It checks the
written argument head, not arbitrary names below that head. It does not
assign value kind to phantom, row or higher-kinded parameters, add
argument arity checks, or infer new compound types.
