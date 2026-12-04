# I-124 stages / C631 stage 2 fixed inventory

Stage 1 was proved, audited and independently replayed before beginning this
extension. Freeze stage 2 separately: `ScopedTwoOrdinaryStructuralInputsI124`
and `ScopedActualPositionPrincipalityI124`. It is the first stage-2 cycle, not
a new claim about Rust lowering or the whole language. As of the freeze, the
position solver theorem is proved; the byte-checker bi-implication is not.

## Fixed grammar and the position guards

| Guard or generated field | Independent source correspondence |
| --- | --- |
| Final LF, UTF-8, original line blocks, written producer and recursion, written paired call | CanonicalMulti requires full original respelling and original occurrence plus lexical role/impl/where/argument tokens; no decoder-success premise. MultiHeaderPartition keeps distinct lexical branches for the added multi-role and its impl headers. |
| Role's number of ordinary inputs and ordering | MultiRoleWritten reads the unique original role declaration; MultiHeadWritten pins method and arity two, independent of outputs. The first pattern in the actual impl header fills position 0 and the second fills position 1. Body validation and declared arity subsequently check each relevant declaration. |
| Kind, actual typed shape, nominal tag, recursion/release | Only ordinary value kind in this slice. ArgsActuallyWritten has one real use of the one released binding in exactly one argument, and the other written argument is a ground nominal constructor. WrittenShape reads the original nominal, direct recursion, list capture or one-field record capture. Source2.shadow preserves declaration ordinals and only runs the earlier physical **ground producer and fresh read**; no consumer candidate is read from a shadow head. The actual source spans replace the recursion field/call and release-use site in that reused proof data. |
| Actual original head/argument spans, positions, endpoint IDs | headSites uses exact heading byte offsets and each emitted token; argSite uses both exact written prefixes. MultiPositionsWritten independently indexes the two argument sites and their physical endpoints and requires every generated visit to match one of them, with the same position. A canonical recursive root is the same fresh node; a constructor around it is not made a root self-cycle by moving a slot. |
| Candidate matching, normal or structural head | WrittenVisit is independent rules for capture, nominal, list and one-field record (same field set), and reached recursive constructor. PairMatch requires no definite mismatch at either position. An output cannot turn a miss into a hit or split a tie. |
| Position order at K2 | A definite ordinary mismatch at another position rules a head out regardless of order, as K2 applies to ordinary **matching** heads in §6. The paired scan retains both position receipts but only an eligible head contributes a K2 return. Root cycles, reached constructor paths, and reached where positions are distinct. PairInspectsCycle and PairWhereReaches specify source-level occurrences. No claim about a comparison that itself needs a not-yet-known shape. |
| Where child arity, shape, and output-only variables | RawWhereWritten reads the exact child role, ordinary argument count and actual written named label. Paterson compares sums of constructor/variable sizes and per-name occurrence counts of **only ordinary arguments**. Generated named outputs cannot appear in those ordinary inputs. Repeated head variables, tails, compound signed/row positions, visibility, imported names and a successful yet unresolved new where are outside this slice. The multi-input projected where in the slice is reached at a canonical cyclic child; the grounded projected producer still uses the original checked procedure. |
| Unique holder and physical reservation | RawProjectedHolder selects the original where supplying the projected *ordinary* written binder and its named member. No pre-expanded equation; preserved child positions, RHS and where bytes, and a dedicated generated cell disjoint from the recursive node. Captures of variables carry written position/path; CycleCaptured independently identifies which actual value is again at the cycle. |
| Actual method body, two closed plain RHSs or one projected output | MultiBodyWritten is the source body/signature rule from stage 1 plus the exact written role member and output shape; the default mark/body site is computed on actual bytes. Head eligibility never uses that result. |
| Real release followed by independent decision | RawMulti supplies lexical observations, the old raw producer proof, actual two original argument spellings and use, well-formed declaration rules and source domain where a candidate or an early cycle exists. There is no passed matched-seat list, inspected path tape, ground fit, receipt, expanded equality, result or winning head. MultiReportWritten says K2, one matching safe head, or an ambiguity of two distinct owners; acceptance compares all computed wiring. |
| Fresh regular solver | From each real written position use its own two ordinary equality inequalities, with position, byte site, ordinary kind and separate pair of endpoints; neither direction can be lent to the other position. The fixed solver target compares all independently specified regular source models to all models of the produced scheme via §10.23 / §10.21; it is not a claim of principality for role election. |

Original files use the same one-return recursion and nominal released value.
The two-position examples isolate a difference only at the second position,
a structural-head and nominal-head tie across positions, a real K2 reached
only in the second input, both declaration orders of an independently
mismatching head, and a projected where with two ordinary inputs. Negatives
include swapping positions, mistaking a named output for an input, head arity,
miswired physical positions, Paterson size, occurrence count, and a generated
output used as input. See the replay beside these exact original files.

This does not choose a general K2 model semantics, compile arbitrary nested
where chains, or claim that out-of-slice programs are language rejections.
