# C666: an exact executable *local* source certificate

Given the raw source bytes, supplied leading decomposition, payload,
and successor, the checker does not trust an external byte range.
It computes the interval, checks its bounds, extracts the exact input
bytes and compares them with the supplied strings. The theorem
`certify_exact_raw` is an iff with an independently stated raw
concatenation relation whose before/after witnesses are existential.
In the forward direction, the witnesses are the actual input slices.
The arithmetic extent and raw-byte equality are both enforced.

Two controls identify the remaining authority gap. Using the archived
`else` original at the same successor, the exact bytes can be split as
one leading space then `else`, or as a local claimed payload ` else`.
Both local certificates are sound for their stated partition but do
not say which ownership is valid for the lexer. A locally matched Item
can also be preceded by invalid UTF-8 bytes. Whole-file validity and the
actual parser's owned partition therefore remain separate obligations.
Equal-width wrong bytes are rejected. No Rust execution or I-137 freeze.
