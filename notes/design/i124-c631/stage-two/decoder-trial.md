# Isolated whole-file decoder trial, C631

Do not substitute this experimental module into the frozen
`decode2`, `checkMulti` or spec. The only behavioral change under test is
reading the first field separator at each recursive pattern, via
`readFirstFieldTrial`. Both ordinary head parsing and where-input
pattern parsing use that same trial. The top-level UTF-8 and exact
respelling gates and the executed `runMulti` remain the same.

Sixteen focused runtime checks pass. The original full nested fixture is
decoded to the independently authored source, and the **unchanged**
run picks row 12. A nested where input is restored in the isolated
reader and reproduced as a loss in the frozen where reader (not a claim
that this synthetic where is a well-formed release program). The 12
older fixtures retain exact decoder results and full optional wire
results, including the original negative cases.

The recursive pattern-level parser theorem is universal for lexical
`Pat`. File-level evidence for this trial is a focused regression,
not a proof of all file decoding or of a revised byte-checker theorem.
No rule for language semantics, K2 priority, Rust lowering, or
integration has been changed.
