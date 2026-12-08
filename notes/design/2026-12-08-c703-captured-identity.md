# C703 — captured polymorphic identity in ordinary records

I-146 §3. Use the same resolved visitor with the verified early
record-width hook. Compare an ordinary let-bound identity
captured by a later record-producing lambda, with an independent
source typing judgment (§10.5, §10.26.5). An identity read is a
source lexical binding; no typed fixture, external answer, or
post-solver candidate is supplied.

The independent contract for a variable is inclusion in the set of
instantiations of the pure identity arrow. A polymorphic stored
identity has this contract both ways. A computed let retaining one
chosen identity instantiation only has inclusion; do not equate its
typeability at a different argument with the polymorphic case. When
used in a call, the computation returned by a polymorphic identity
has exactly the upper results of its actual argument, including its
row. Prove this using independent variable and application rules.
Finite chains of captured identity calls in fields preserve this
model; ordinary typed-width records and closed symbolic family data
can use it compositionally.

For the existing visitor, saved poly reads must allocate normally,
with the freshly opened identity frame's variable substituted by
the actual argument code. After a call the temporary identity slot
is not in the fragment's value/row result, but the counter is not
rewound. Separate the genuine formal of the record lambda, transient
slots, and retained symbolic centres. Prove agreement under any
centre valuation and declared output for supported finite use trees,
without pinning the exterior or the final fragment yet. Keep the
old genuine residual and all frozen code. No new language rule.
