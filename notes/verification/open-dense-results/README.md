# Open dense result annotations

A result annotation in a checked function signature can retain the element
center shared with an input. The executable return must carry the matching
dense constructor: a vector has no row packet, a matrix has one. Returning
that operand neither fabricates rows nor introduces a scalar conversion.
The ordinary signature graph supplies the shared center; a value binding
outside the header does not introduce the named type variable.

The regression fixture `lexical-nominal-and-dense.json` covers ordinary,
grouped and explicitly pure result annotations. The probe also exercises
incompatible result constructors, rigid shared element centers, separate
type variables, empty rows and nominal declarations with similar
spellings. It records the full outcomes from checking, ordinary execution
and experimental CPS separately; unsupported experimental cases are not
counted as ordinary successes.

```sh
cargo test --locked -p yu-core --features syntax,cps-experiment --test script_lexical_nominal_and_dense
python3 notes/verification/open-dense-results/check.py target/release/yulang /tmp/dense-results.json
node notes/verification/lexical-reference-annotation/check-centers.mjs cli target/release/yulang lexical-nominal-and-dense
node notes/verification/lexical-reference-annotation/check-centers.mjs playground . lexical-nominal-and-dense
```

The invariant element center is the constraint of §6.5, and the vector and
matrix distinction is specified in §4b.2–3. The regression is not a proof
that every Rust inference graph corresponds to the Lean kernel.
