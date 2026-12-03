# C596 / I-115–I-116 / S1 continued

Input is raw UTF-8 source ByteArray only; do not take File, rows, CST receipts,
typed packet, selected dictionaries, or an outside successful check. Parse
canonical literals with a finite deterministic scanner (ASCII delimiters,
whole Unicode bodies). Parse all five original statement kinds, maintaining
source order, and retain byte ranges excluding separators and trailing LF.
Validate canonical spelling and original binding/arity via existing SyntaxScope
grammar gate on the newly recovered rows. This does not change Rust or S2.

Reference: for an accepted candidate file, read every owner at its actual
byte range and match the entire written statement, with no gaps other than
canonical separators. The reference depends on actual file bytes and the
declared lexical/binding conditions, not on resolver answers. Prove accepted
soundness and, once scanner roundtrip is established, all SyntaxScope files
roundtrip from their raw bytes, with exact row/owner reuse. Check original
12 supplied real parser fixtures unchanged plus input mutations and at least
one newly authored positive example. Audits: invalid UTF-8, trailing material,
authored lexical difference vs synthetic overlap, Unicode shift, exact order,
positive mismatch parses (do not reject after selection while in S1).

## Observed production boundary

The fixed C594 predicate excludes quotes, backslashes, CR and LF inside the
body but does not exclude percent. For the concrete original body
"prefix %{u} suffix", the official Rust parser has a StringInterpolation
node with no syntax recovery. The fixed canonical spelling still stores the
whole written text in one body field. Therefore exact written-file recovery
does not certify a production plain-literal classification. The separate
decodePlainAssociatedFile gate rejects associated fragments whose impl body
contains percent. This states an additional, explicit condition without
rewriting C594. No generic equivalence to the production parser is asserted.

The no-preassembled-File API and optional CST receipt adapter are distinct.
A child receipt list is not a digest of original bytes: the final binding can
change at equal width without changing a single associated child. The raw
decoder reruns first and returns the new file, so reusing those observations
cannot result in reusing the old parsed file.
