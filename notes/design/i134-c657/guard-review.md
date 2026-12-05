# I-134 C657 pre-freeze guard review

This reviews the public C654/C655/C656 observer and its focused contrasts.
It is not the I-134 outer proposition and does not start the three-cycle
count. Source pins: integration 1258475ea30ce155b49846f96b4a588a854902c7,
C656 final 198d2c35104f895ea2d72029d0c22b15c9845d91.
I-136's original diagnostic occurrence fix was previously added by C651,
without claiming general checking of child role declarations or bare impls.

| Source check or result | Evidence and what the check does not say |
|---|---|
| UTF-8 framing, original path, ordinary call at ordinal 15 | EntryReadWritten, BlocksWritten and CallWritten independently identify original slices. The hidden/ordered variants preserve the 567-byte entry; the pure variant changes callback and its width, so later positions shift by two bytes. |
| Read whole admitted static roster | OriginalMethodsWritten and LoadedTokenWindowsWritten retain my/our/pub child rows together. Static checking is separate from selection. C651 binds the static diagnostic to an actual authored call; neither it nor this work extends child roles or bare impls. |
| Callback and row anchors | ArgumentWritten and ArgumentWindowsWritten separately read the operation or pure literal, binder/return positions, construction and argument. Empty actual row is not inferred from a return annotation. The pure source retains the same authored child header. |
| Candidate roster and visibility | WhereInputWritten items include all recognized loaded children in original order; WhereElectionWritten projects only visible among them, before optional output/dictionary. An exact row receipt can be legitimate for an invisible row without authorizing selection. |
| Physical capture, root inspections and K2 | WrittenVisit and WhereCycleWritten are independent of dictionary readiness. The two ordinary examples both capture the field without inspecting the cycle, then coexist; opposite source orders retain two distinct head windows and remain ambiguous. This is not a weakened general K2 rule. |
| Earlier producer, recursive read and release | PreludeOriginWritten and WherePreludeAgrees link the original declarations, normalized solver and recovered graph. ReleaseTokensWritten certifies both reconstructed type and body locations; non-selection retains this evidence. |
| Actual release vs ready dictionary | The existing optional ReadyDictionaryWritten only succeeds for a kept head and its exact paths. An authored no-match, ambiguity or K2 does not yield a dictionary; that absence is not a parse failure. |
| Semantic row direction | SourceRows and source_computed_scheme_exact quantify all assignments under the fixed physical seed. The declaration's binder identity is equality, but actual-to-head is one directional inclusion; adding a fresh family only to the head gives a strict model. Exact checkReceipt independently detects a reversed or missing edge and a cross-root report. |
| Known upper branch | TerminalWritten655, UpperStaticWritten655, BoundRowWritten655 and UpperChoiceWritten655; C656 physically links the earlier release and projection. The current outer router commits to marked upper syntax, not to a proven upper member; a known absent upper member produces no result. This is a coverage gap against spec §6.4 priority by first successful stage, not a general language rejection. |
| Upper-to-role fallback | Need an independent original relation covering absence of field and companion, actually visible applicable role candidates, their permitted inspection and same-origin release/dictionary. For literal singleton record whose field payload is only captured, candidate visits can be parameterized over every payload, so a fabricated function encoding is unnecessary. General fallback and nested producer/delay remain open. |
| Retained specification boundaries | No extra user semantics chosen: original files and occurrence remain the only external input to the existing checker. No unknown receiver/effect-based search, arbitrary upper payload inspection, nested import, bare impl, higher rank, global graph saturation or Rust/compiler result. |

Source references:
- [spec §6.4, known receiver and search order](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L279-L305).
- [spec §6.2, loaded-file checks](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L60-L75).
- [C650 independent audit §7](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/notes/design/supervisor-audit-2026-12-05-c650/README.md#L87-L105).
- [C655 prior inventory](../i134-c655/guard-inventory.md), [C654 ordinary inventory](../i134-c654/guard-inventory.md), and [C656 report](../../handoff/dots-cycle-656.md).
