# C701 working scope and next checks

- The original retained self control and arbitrary trees of such calls
  now have actual independently checked readbacks. Whole-root and
  root-independent calls share ordinary lexical allocation. Positive
  compound arguments built from pairs/variants and an arbitrary
  higher-order data payload of the form `f (\g -> g payload(f))`
  also have all-model proofs. The direction-sensitive checker handles
  both rows and values at both signs.
- The joint call/close trial proved fresh allocation and conservation;
  it recovers `\f -> f (\g -> f g)` with two actual outward
  obligations and the exact existing public code. This is *not*
  already included as a general rule in the certified layer union. Keep
  the structural proof of more than a single outward pattern separate.
- The C700 eager gap is closed: for every nonempty finite authored
  capture batch, the initial saved binding and the speculative reify
  are checked independently of the arbitrary body; the actual shared
  visible readback agrees with every declarative result. Do not unfold
  the whole guarded evaluator under a symbolic body.
- Family shallow data (literal, empty record, Unit operations, pair,
  variant), aligned two-site send, and arbitrary nonempty same-mask
  callback products are formally checked from source-only syntax.
  Same-mask products track every actual leaf and a shared tail with the
  full capture predicate. Different named identities are not collapsed
  merely because ground centre valuations agree. No new public row form.
- The joint constructor case accepts already-proved Boolean guards, while
  the actual `\f -> f (if f () then f else f)` control is typed and
  remains deferred. Extend the ordinary scope ledger with a delayed
  result-slot Boolean condition; the independent normal form is useful
  as a regression oracle, not to recognize that AST. Preserve actual
  result rows and replace both use and residual views consistently.
- The old eight common-rendering controls stay intact. No final F',
  exterior entry, or (a)–(c) has been fixed. In particular exact coverage
  for all higher-order / symbolic captured-record / polymorphic escape
  syntax compatible with CandidateF remains to be established; separate
  protocols and a set of positive controls do not imply that theorem.
