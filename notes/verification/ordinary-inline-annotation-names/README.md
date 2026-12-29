# Written names in ordinary inline annotations

A free function or named immutable lambda can be left without a demanded
specialization, but a bare type name in its expression ascription still
has to resolve in its lexical scope. The same name under transparent
parentheses has the same requirement. A resolved standard list or array
also requires a known element annotation and a saturated value type.
The same saturation check rejects applications of known scalar heads.
Ordinary tuple components and visible record field types, including
those nested in a standard sequence, resolve their written bare names.
An earlier required record field hides later fields of the same name.

Run the actual CLI:

    python3 notes/verification/ordinary-inline-annotation-names/check.py "$candidate" --before "$base" --json report.json

Use a built Playground Wasm package for the incremental path:

    node notes/verification/ordinary-inline-annotation-names/check-playground.mjs "$PWD"

The checks cover dormant ordinary bodies, local expressions and direct
lambdas, valid scalar names and aliases, unknown namespace heads, standard sequence element names (including nested lists), intrinsic
arity errors, exact name/type diagnostic sites and suppression of output.
The same existing lexical name check resolves the bare head of a plain
type application at a value site in a signature or inline ascription.
Known nominal/alias heads, standard dense heads `vec` and `mat`, and
sigil variables remain valid; arbitrary
application arguments, record spreads, row contents and call-tail
applications retain their existing elaboration. Product leaves
add name resolution only, not new arity checks or compound-type inference.

Qualified heads in dormant ascriptions use the existing signature
namespace and complete bundled-export checks. These include applied and
unapplied heads of visible product/standard-list leaves, which have the
same name obligation as the outer type. Arbitrary applied arguments and incomplete
standard export tables retain the prior resolver. Valid qualified nominal,
generic alias, reference and collection programs are tested alongside absent
namespace heads and closed standard-module members. Associated-output
resolution is also checked in an ordinary entry, without requiring nested
module support for role declarations.

The bundled standard regex and path leaf modules have complete source-derived
export tables. `std::text::regex::captures` and `std::text::path::of_bytes`
are value declarations, not types; a dormant annotation such as
`our p(x)=x as std::text::regex::captures int` is therefore rejected at
`::captures`. A missing value in a dormant branch is rejected at its own
qualified name. Ordinary regex calls and `std::text::path::path` remain
valid, as do local modules that shadow `std`. The same name check applies
in linked files and on Playground edits. This is name resolution in the
resolved-declaration premise of §6, not a new typing rule or an end-to-end
Rust-to-Lean proof. Incomplete host or prelude export tables remain deferred.
