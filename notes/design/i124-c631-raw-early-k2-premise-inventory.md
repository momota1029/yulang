# I-124 / C631 fixed stage 1: authored declarations and early ordinary demand

The C629 audit accepts the frozen Lean proposition **as written**, but its forward
witness carries already-produced default/origin, inspection and named-equality
fields. It also lets a safe ordinary associated-type declaration abort the
whole inspection list before reaching the genuine recursive item. The repair
does not edit any frozen C629 declaration. Stage 2 (multiple ordinary inputs)
is not started during an unfinished stage 1.

## All source-side data fields and what they read

- At the outer split the independent `Canonical bytes q f` identifies UTF-8,
  literal source lines, their declaration tags, one direct recursion and the
  actual final method occurrence. Its original byte predicate is unchanged.
- `p : ProjectionAt` has exactly five *lexical* fields: **owner** is the
  actual impl row, **outputOrdinal** its written RHS ordinal, **output** the
  associated output name, **binder** the identifier on the left of the written
  projection, **member** the identifier on its right. `ProjectionWritten`
  ties these to the unique written projection; it does not supply a reservation.
- `RawProducer` has 17 fields: **seedName**, **seedTag** from the literal
  singleton receiver, **seed** its enum declaration row; **root**, **impl**
  the row and written parent impl; **roleRow**, **role** its explicit referenced
  role row and declaration; **parameter** the written ordinary head binder;
  **l**, **r** first and second written where scope; **left**, **right** their
  two `RawLeaf` declaration references; **output**, **nominalRhs** the first
  written output name/RHS; **outputName**, **outputTag** the name/tag in the
  literal constructor body; **outputEnum** the row of that written enum.
- Each `RawLeaf` has six fields: **row** and **impl** the reachable ground
  implementation row and its written declaration; **roleRow** and **role**
  the row/value of the role referred to by the written where; **slot** its
  written named output identifier; **expectation** the written RHS of that
  named argument. Neither leaf includes text chosen by a dispatch result,
  origin, even an effective member value, or a default flag.
- The predicates on these fields require exact lexical row membership, unique
  role and enum lookup, the actual ordinary-head spelling, where order/binders,
  actual method signature and matching ctor tag. `SoleHead` is a raw
  quantifier over declaration positions matching the ordinary input/method;
  no hit or winner object is supplied. `RawBody` relates optional written
  body slots, independent method name and literal-text grammar.
  `RawType` reads actual member name/ordinal/default RHS, optional explicit
  RHS and actual enum declaration. The names used in the three ground source
  equations are quantified as the written names governed by those rules.
  `RawAgreement` and `RawReads` compare the written variables/names in the
  two equations and parent RHS; no environment, model, resolution result,
  previously produced write or ordinary solver certificate is supplied.
- `RawPlacement` checks literal number, names and order of written outputs,
  the written projection holder's where and role/member declarations,
  uniqueness and the appropriate left/right reference. It does **not** carry
  optional producer reservation, exact site/position, generated cell or named
  equation. These are reconstructed from that syntax.
- `RawConsumerWritten` is universal over ordinary matching declaration rows.
  Each row is the capture-only shape (no where; ordinary closed nominal output
  is allowed), or the real reached one-where projection shape. The role and
  all relevant body declarations must be well-formed in this fragment. This
  is a predicate of raw declarations, **not** an existential or supplied list
  of computed matches, inspections, spans, hits, owner receipts or returns.
  The placement alternatives say where the uniquely written projection
  occurs and that there are actual matching raw heads. The source side has
  no `NewReport`, `NewWire`, `Result` or pre-elected outcome.
- `WrittenRecUse (recView f)` checks the actual recursion callee/formal and
  the second call's written use of the first result; the independent nominal
  annotation equality is to the real ctor spelling, not a fresh-read/grant.

## Run guards and target boundary

The established single original decoder, ground producer, real physical release,
phase-1 ordinary-equality read and §10.21 fresh graph are retained. Input points
are computed from all heads and actual bound where inputs only. K2 uses those
points on the freshly solved graph *before* any consumer metadata or election.
The metadata stage subsequently certifies the well-formed-declaration slice;
`NewWire` keeps this distinct from `Early` and from the blocked reservation.
A check on an invalid declaration is not a language-level first-diagnostic
policy. We can independently test early K2 and failed metadata for a malformed
safe-side default without choosing between declaration failure and K2 for that
invalid program. The intended proof will establish that, in the admitted slice,
the early return is exactly the reached where and never a generated output.
After no return, a two-hit keep remains an explicit ambiguity, with no winner.
Out-of-slice cases are not spurious language rejections.

Fixed: `ScopedCanonicalRawEarlyK2RepairI124`, one original UTF-8 and call.
Forward produces both accepted report and actual wire; reverse recovers a
raw-source witness and the independent report relation for every accepted
claim. The exact executable wire is compared as a whole by `check` and is
not a forward argument. The main obligations are raw ground reconstruction
(including the explicit/default alternatives, written equality and holder),
source-to-early-point coverage and classification, and bidirectional original
acceptance. The subsequent proof modules may neither change this proposition
nor use the cache, diagnostic policy for malformed source, or stage 2 to
replace those obligations.
