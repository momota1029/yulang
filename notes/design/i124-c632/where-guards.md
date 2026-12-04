# C632 I-124: exact ordinary where guards and a missed written condition

At integration 49bfd6c199ac246e5891d6135c96f5439a490e77, the C631 frozen
forward claim remains refuted. The independent actual position solver
theorem remains proved. Nothing here changes the frozen frame.

## Exact guard scopes

* `check_paterson_exact632`: for every parent impl and where clause,
  the frozen test equals the independent Paterson predicate using just
  the ordinary input positions, all name multiplicities, and no
  captured output-only name. Names absent from the ordinary input LHS
  have count zero; the compiled finite all-check loses no bound.
* `validate_where_unique_exact632`: for every source, impl and clause,
  the isolated named-member validator is equivalent to the original
  `RawWhereWritten`. On a named equality it uses unique `getMember`
  rather than accepting any occurrence of the label.
* `unique_projected_holder_exact632`: for every original source,
  projection, parent impl, ordinal and claimed holder, reading that
  particular ordinal with the isolated uniqueness check is equivalent
  to `RawProjectedHolder`. It does not inspect K2 or choose among
  implementations or actual reached holders.

## Actual byte examples, not a repaired universal theorem

Starting from the published valid two-input where control, duplicate only
`type out` in the child role `Probe`; optionally include the explicit
`out = 'g` equality in `where Probe('a, rose, out = 'g)`. In both duplicate
cases, the **frozen** decoder and checker accept the original bytes, with
a K2 report **and a holder reservation**. The return is at child input 0,
while the recursive outer argument was at outer position 1. There is
no unique written `out` in either duplicate declaration. Lean proves
the corresponding concrete decoded Source2 admits no RawMulti witness
for *any* p/x/shapes; the 24 runtime checks link those sources to the
literal UTF-8 bytes, frozen acceptance, and the isolated rejection of
the duplicate holder / named member. This is not yet a composed Lean
refutation of the **existential** reverse clause over *every* spelling
of the same byte string. That requires exact ingress or uniqueness of
the independent canonical source. No new global diagnostic order is
chosen on malformed declarations, and K2 order on valid inputs is not
modified.

The same-source lexical work is independent: ordinary head order,
nested patterns, and the optional named where output all round-trip
through the actual separately published C631 reader trial. A raw where
premise already forces an ordinary input (arity one for old roles, two
for the new role rows). No special "parser succeeded" predicate or
successful source witness is assumed.
