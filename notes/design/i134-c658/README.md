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
