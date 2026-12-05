# I-134 pre-freeze C658: original producer evidence beside bounded fallback

The input is the original UTF-8 files and a path/occurrence; no solved
producer, decoded receiver, active candidate, or token witness is an input.
First run C657's original classifier. Its old results are unchanged,
including static diagnostics. Only the bounded fallback branch can
receive the new certificate, whether its role election keeps a head or
not. There is still a bounded fallback when no authored producer exists.

The certificate reconstructs an independent earlier producer against
the original frontier and callback. It checks the recursion declaration,
preceding release, projection RHS, and both children's type/body windows.
This does not treat the old solver carrier's terminal placeholder as a
recursive read. Projection and the earlier producer solve do not inspect
that placeholder. No dictionary, K2 precedence change, compiler wiring,
or general I-134 theorem is produced here.

In the positive fixture, the role method returned by the bounded fallback
is in `h.yu`, but the earlier release and all seven of its source
windows are in `e.yu`:

| Source | Bytes, half-open | Meaning |
|---|---:|---|
| `e.yu` | [501,522) | authored recursion |
| `e.yu` | [524,542) | earlier real release |
| `e.yu` | [327,337) | projection RHS |
| `e.yu` | [44,45), [85,87) | left type and body |
| `e.yu` | [113,114), [154,156) | right type and body |
| `e.yu` | [543,573) | actual terminal fallback call, occurrence 15 |
| `h.yu` | [39,40), [45,47) | selected role method and literal body |

The kernel identifies the exact recursion and release offsets and certifies
all seven producer windows against the original bytes. The other concrete
offsets above are the observed output of the runtime check, not additional
numerical kernel equalities.

Start with `ActualReport658.lean` and `ActualAnchors658.lean` for the
full 574-byte entry and 48-byte child. `CompactNegative658.lean`
proves that the earlier source without a producer rejects every forged
certificate. `PacketChecks658.lean` proves acceptance is exactly the
independent authored relation and rejects any changed complete packet
for the same source occurrence. `CrossFileRuntime658.lean` distinguishes
a moved or edited imported role body (which changes the result) from the
earlier entry producer (which stays unchanged).


## Separate nominal upper-absence boundary

`NominalBareGap658.lean` proves both directions for a single valid
one-line nominal owner with no `with:` block, an actual enum
constructor, a different field name and clean static source. A failed
decode and a malformed or duplicate owner do **not** count as proof of
absence. `ActualBare658.lean` applies the relation to the 221-byte
original entry and proves the old upper result is absent.
`NominalAbsence658.lean` separates this witness from one for a real
but differently named companion. Neither case elects a nominal role
or changes the original fallback observer.

`TerminalLocalityRuntime658.lean` changes the terminal binding while
holding the seven earlier source windows and the earlier solve fixed.
`AmbiguityRuntime658.lean` reverses two real imported candidates.
Both leave the earlier producer available. The ambiguous report carries
no selected head or ordered roster field; both canonical reports coincide.


`NominalAbsenceAt658.lean` composes both nominal absence forms with
the actual marked frontier and clean static inputs. It uses the same
original path and occurrence as the old reader. `fixture-audit.py`
separately checks each published UTF-8 buffer and the displayed spans.

A closed (not necessarily empty) abstract where request and a where
argument that directly requests the captured field are separated by
`WhereNoninspection658.lean` and `WhereFieldCriterion658.lean`.
See [the guard boundary](guard-boundary.md). No changes are made to
the admitted where-free fallback classifier. The effect-to-pure control
changes the callback's actual row and shifts the two later entry
anchors; it does not choose a different role or alter the earlier solve.
