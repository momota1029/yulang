# I-137: proposed guard-to-source map (pre-freeze)

Inputs that can be nominated by a caller: original file byte bundle, path,
and one lexical occurrence ordinal. The source window, candidate packet,
selected environment, parse acquisition and static roster are not premises
the caller gets to assert. The fields below are read from those inputs or
compared inside the independent relation.

| Stage | Derived evidence | Relation / failed condition |
|---|---|---|
| Load tree | Actual C648 lexical loader selects one entry and direct children | Original file/path uniqueness and archived supported scope; load failure is neither clean nor a diagnostic |
| Lexical occurrence | Archived pack selects one half-open byte window for path + lexical ordinal | Not interchangeable with node-only root rank or raw syntax child index; wrong path/ordinal fails before admitting a supplied product |
| Original raw side | Exact source spellings / lexical state at this cut | Independent of diagnostic membership and of candidate availability; a comment, malformed argument or shifted field is not proof of a written call |
| Source acquisition | One `ParsedFile` owns the original bytes, environment, root node, and structural recovery projection | Must be checked concretely against pinned `yu-syntax`; matching lengths, path, reported strings or caller certificates do not suffice |
| Native owner and children | Unique selected root owner; receiver, field and argument spans of the same chain | Rank among node children, original physical spans, and complete known recovery; a failed recovery lookup is not an empty list |
| Static route | Actual nonempty C651 scanner list and its original file-qualified windows | Both execution and submission use exactly this ordered list; same set and byte-reproducible forged provenance are insufficient |
| Normal route | Actual old C648 report, wire, and source trace if the old scan is empty | Pass through unconditionally with respect to the new diagnostic gate; not rescued after a scanner/read failure or after rejecting a diagnostic |
| Output | Either the unchanged normal answer or exact old diagnostic with independently written occurrence | No user-supplied tree, packed entry, role winner or submitted wire can choose the branch |

The first missing equivalence for the diagnostic route is
`DiagnosticCompletenessObligation`, restricted to a nonempty archived
packet and the independently written spelling. Existing Lean results
identify the exact logical boundary, but the product in the archived
differential runtime is a controlled test value. The native producer
must still be the same real parse, with its own root/recovery projection.
The dependency-closure audit concerns original Lean only; it cannot
serve as a Rust evidence substitute.

The existing Rust runner already covers source/fixture pins. Because
`cargo metadata --offline` is first, an authentic host needs Python 3.11+
and the locked dependencies already present in the same Cargo cache
before the unchanged runner is called. No CI edit, guessed observations
or second request is needed.
