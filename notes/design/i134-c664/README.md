# I-134 preparation: inverse for the exact type-level label code

The retained `labelKey` folds the original UTF-8 byte array in base 257,
with digits byte+1. The new decoder takes quotient and remainder, rejects
zero digits in a positive code, and is total with an internal decreasing
argument. Strict Lean proofs show both inverse directions for byte lists
and, after UTF-8 validation, both directions for exact string spelling.
Numerically decodable bytes can still be invalid UTF-8. No Unicode
normalization or name folding is applied.

The replay hashes the original label declaration and checks its formula
against the standalone proof. It checks the two exact C663 source blobs,
extracts the recursive field from their fixed literal shape, and verifies
that the prior logged field code 111 decodes to those exact spelling
bytes. The two C663 graph allocations 28 and 32 are inherited logged
evidence. This replay does not re-run their wide graph builder, supply
new physical occurrence authority, or claim an I-134 final theorem.

Run `bash replay-label.sh CHECKOUT LEAN_BINARY EMPTY_OUTPUT`. This is
preparation only; no I-134 cycle count started.
