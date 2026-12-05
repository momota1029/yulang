# Independent audit of I-132, cycle 646

2026-12-05. Audited the role-route retained-release repair in a fresh clone. The origin fetch completed within the 60-second limit. The proof sources came from `05bbe37f52f58305831269ec286a6bbb1dcde7cb`. The audit branch is based on the fetched `origin/integration/m1-final` at `a962b13910fb4c1c9bf6b014a75ddfe9a6cb940f`, with inbox blob `f19a8181681556a1ef34066089b0c8f30eb0de30`. The fetched `work/dots-main` tip was `7b01da55e058ac2ba1af5e66bd414320294410c4`. C647 records that it is waiting for this audit. [I-132](../../plan/dots-inbox.md#L1620-L1638) · [C645 audit](../supervisor-audit-2026-12-05-c645/README.md) · [C646 handoff](https://github.com/momota1029/yulang/blob/7b01da55e058ac2ba1af5e66bd414320294410c4/notes/handoff/dots-cycle-646.md) · [C647 handoff](https://github.com/momota1029/yulang/blob/7b01da55e058ac2ba1af5e66bd414320294410c4/notes/handoff/dots-cycle-647.md)

| Point | Verdict |
| --- | --- |
| 1. Freeze discipline | Pass. The frozen proposition, both supporting modules and the guard inventory retain their blobs. Earlier statements, proofs and refutations retain their original blobs. |
| 2. Premises | Pass. Bytes and occurrence are the caller inputs. The role origins and the full election are derived. The inherited producer unique-head condition stays in the written fragment. |
| 3. Original repair and fresh cases | Pass. The original still selects `.kept 12`. Its four public origin slices authenticate the written tokens, including right type `[797,802)` and body `[862,873)`. Three fresh accepted cases and one Unicode-identifier rejection control cover the lexical boundary. |
| 4. Conservation and wire | Pass. The report equivalence holds in both directions. Independent controls exercised selection, no match, role ambiguity, K2 in both orders, upper field and companion priority, upper ambiguity and absent reports. The physical bridge and original-byte guarantee apply to the accepted public role wire. |
| 5. Both directions | Pass. Two authored source witnesses exercise forward and reverse on the same accepted pairs. Kernel checks exclude every claim and source witness for the three malformed inputs at the tested occurrence. |
| 6. Strict verification | Pass. The focused Lean closure, published and independent runtime probes, compatibility replays and axiom audit passed. |
| 7. Scope | Pass. The result covers the stated single-file fragment, including the inherited upper restrictions. The ASCII identifier limit is explicit below. |

## 1. Frozen files

The freeze is `5c7b19f9f22c1ba015ba3ef6831a3933bbd5ec75`. The proof and fetched handoff descend from it. The following blobs match at the freeze, proof and fetched branch tip. [Freeze](https://github.com/momota1029/yulang/commit/5c7b19f9f22c1ba015ba3ef6831a3933bbd5ec75) · [Proof](https://github.com/momota1029/yulang/commit/05bbe37f52f58305831269ec286a6bbb1dcde7cb)

| Frozen path, with Lean module prefix `GeneralDeclarativeI65I74SurfaceA2` omitted | Blob |
| --- | --- |
| `I132Goal646.lean` | `edeb1661b1b45836b93fe0771375bf7da25fcc70` |
| `I132Original646.lean` | `f2be0bc7e5497ed3d5e0428d65f8b73ab6480078` |
| `I132Repair646.lean` | `e9ab984569981fc47546f326fab02094aaf983a7` |
| `notes/design/i132-c646/guard-inventory.md` | `c42dca801147f8e961502e84b171a752f2a7b601` |

I compared trees with `git diff --diff-filter=CDMRTUXB --name-status 5c7b19f9^ origin/work/dots-main -- lean spec notes/design`, which returned no changed, removed or mode-changed inherited path. The C645 proof and the parent of the C646 freeze also agree under `lean/`, `spec/` and the C643/C645 evidence directories. The C645 goal keeps blob `12f9c34e64b3479894e2313e383ba60e7b5a4061` and the C643 goal keeps blob `166dcc1df303850483babadd017f00ffdce19742`. The scope refutation and older negative evidence remain in the inherited tree.

## 2. Premise and guard correspondence

The theorem starts with `∀ bytes q`. Forward ranges over every `src` satisfying `SourceWritten645 bytes q src`. The latter pins the authored syntax to the same complete bytes and occurrence. Reverse ranges over every proposed report and wire and recovers a written source from successful verification. The pair can claim a selection or a span. Success requires the whole pair to equal the one computed from bytes and occurrence.

On the source side, `RawProducer`, `RawLeaf` and `ProjectionAt` contain byte-constrained syntax and declaration ordinals. `SoleHead` supplies the allowed I-128 uniqueness of an authored matching head for the producer root and both producer leaves. `RawReads` and `RawAgreement` constrain their written nominal names. The C645 upper source has an existential use site, but `UpperUseWritten` fixes it by byte lengths from the written argument. It has no freely chosen coordinate. Neither branch requires a caller-supplied span, consumer candidate or winner, K2 verdict, origin flag or solver model. [Frozen inventory](https://github.com/momota1029/yulang/blob/5c7b19f9f22c1ba015ba3ef6831a3933bbd5ec75/notes/design/i132-c646/guard-inventory.md) · [Proof map](https://github.com/momota1029/yulang/blob/05bbe37f52f58305831269ec286a6bbb1dcde7cb/notes/design/i132-c646/proof.md)

| Executable guard or construction | Written condition or answer field |
| --- | --- |
| Decode UTF-8, check the lexical envelope, re-emit exactly, and match occurrence | `CanonicalMulti` requires whole-file emission, lexical rows, recursion, the two calls and the consumer row. `ScopedMethodWritten643` uses the extended original `UpperDoc` and adjusts the occurrence by the written block count on the upper branch. |
| Try the upper envelope first and require its requested member, owner and constructor agreement | `WrittenUpperMember`, `ConstructorWritten` and `UpperCoreWritten` constrain the actual declaration and nominal constructor. `UpperFileScope645` also covers all binary impls in the envelope. The upper repair and its original read use are inherited. |
| Upper producer preflight, collision, and the successful upper wire | `UpperCoreWritten` includes the legacy-prefix owner condition on the producer root and both leaves. The collision arm fixes both declaration sites and the call occurrence, with `.noConsumerWire`. The distinct arm carries exact retained-release and original-read obligations. |
| Role fallback after upper absence and no same-name structural field | `CanonicalMulti`, `NoCoreUpper` and the C643/C645 disjointness and replay lemmas pin the fallback to the written role envelope and the identical occurrence. |
| Separate producer and consumer method lanes, find the sole written recursive use and agree on its annotation and argument shapes | `RawAuthored635` has the lane inequalities, `I121.WrittenRecUse`, `ArgsActuallyWritten`, both `WrittenShape` obligations and annotation equality. The retained read grant and fresh graph survive the role repair. |
| Look up the projection, build the producer release, read it and form the fresh graph | `ProjectionWritten`, `RawProducerWritten` and `RawLeafWritten` determine the allowed authored producer. `written_role_origins646` uses `run635_producer646` to identify the exact release used by the accepted run. `ProducerWritten` and `ExactRelease` are answer obligations. |
| Validate arity, unique role, method spelling, distinct head variables, body/associated outputs, each where-role and Paterson | `WrittenDecls635` quantifies over every binary impl row. The source-facing conditions come from `MultiHeadWritten`, `MultiBodyWritten` and `RawWhereWritten`. |
| Enumerate matching seats, build the full visit tape and metadata, elect and attempt projection | `ElectionWritten635` handles no match, unique, ambiguous and K2 reports. `PortsWritten635` and the supported projection phase are answer fields. The repair copies the full report and the visits, metadata and phase. |
| Re-decode the original and find each child at its impl seat and role holder | `written_decoder635` fixes the new decode to the same source. `ExactChild` identifies seat, holder, slot and values. `role_child_impl_written646` excludes binary shadow impls by the authored nominal child head. `role_child_holder_written646` uses `MultiHeaderPartition` to recover the unary declaring role. |
| Read explicit type | At the selected impl there is exactly one named ordinary output, with the expected slot and nominal name. `RoleLeafTypeWritten646` binds the token to that declaration with a false default flag. |
| Read default type | The selected impl omits its output. The reader checks the holder is the same named role and locates the corresponding member and nominal default. `RoleLeafTypeWritten646` binds the token to that member in the holder with a true default flag. |
| Read explicit body | The reader verifies the holder names the same role and the impl body is the role method with the expected string. `RoleLeafBodyWritten646` binds the exact quoted token to the impl with a false default flag. |
| Read default body | The reader checks the same declaring role, that the impl omits its body and that the role's default is the expected method and string. `RoleLeafBodyWritten646` binds the exact quoted token to the holder with a true default flag. |
| Certify the four tokens against the original bytes | `role_decl_splice646` and `role_token_from_decl646` count the original row delimiters and all preceding UTF-8 bytes, including binary rows. `OriginalTokenBytes645` requires a nonempty, in-bounds slice equal to the token's UTF-8 bytes. |
| Republish the four origins and compare the entire claim | `AnswerWritten646` ties the public wire to the exact internal wire and both receipts. `checked_role_public_bytes646` exposes the slice guarantees plus all four public origin equalities. `checkKnown646` verifies the full pair. |

## 3. Original bytes, independent fixtures and mutations

The original input was read from the integration copy of the [C645 fixture](../supervisor-audit-2026-12-05-c645/fixtures/role-late-default-holder.yu), blob `0b63ed3aa24ee28f7a3962fd90ce945b26f9ba9c`. It is byte-identical to the C646 proof copy and to `lateRoleFile646.emit.toUTF8`. At occurrence 16, C645 reports `.kept 12` and its old right body slice `[865,876)` fails UTF-8 decoding. C646's exact public right body is `[862,873)` and decodes to `"既定右"`. The type slice is `[797,802)` and decodes to `azure`. The chosen left tokens are `rose` at `[374,378)` and `"明示左"` at `[404,415)`. The left tokens come from the selected impl and the right tokens from the later role declaration. [Spec §6.1](../../../spec/06-roles.md#L15-L29)

The new [runtime probe](probes/Runtime.lean) locates expectations by literally matching the named declaration block and authored assignment line, then computes byte lengths from the raw fixture. It checks the row, default flag, span, spelling and valid UTF-8 independently for all four origin records, including the public wire fields.

| Fixture | Election | Right type, old to original | Right body, old to original |
| --- | --- | --- | --- |
| Original | `.kept 12` | `[800,805) → [797,802)` · default `azure` | `[865,876) → [862,873)` · default `"既定右"` |
| [Late explicit type and default body](fixtures/late-type-default-body.yu) | `.kept 11` | `[1005,1020) → [1011,1026)` · explicit `indigo_for_type` | `[940,957) → [946,963)` · default `"栞é𠮷—右"` |
| [Default type and early explicit body](fixtures/default-type-explicit-body.yu) | `.kept 12` | `[896,906) → [902,912)` · default `sable_wide` | `[480,501) → [480,501)` · explicit `"右は明示é🦊"` |
| [Late explicit child impl](fixtures/late-explicit-child.yu) | `.kept 11` | `[877,886) → [883,892)` · explicit `sea_glass` | `[913,930) → [919,936)` · explicit `"後置 🎻 右"` |

The fresh accepted cases vary the names, declaration order and earlier byte lengths. They include changed lengths before and inside the selected declarations, combining characters and supplementary-plane characters. The shadow-to-original displacement includes both signs. Left and right cases independently cover explicit and omitted type and body slots. In the last case the selected child impl follows both the binary rows and its declaring role.

I also replaced every occurrence of `sable_wide` in the accepted mixed fixture with the same multibyte identifier `藍界`. The resulting file is valid UTF-8. Both checkers reject it because the inherited `identifier` predicate accepts ASCII names only. This is a lexical boundary of the Lean fragment. [Unicode control](fixtures/multibyte-identifier.yu)

The mutations include old shadow positions one field at a time and together, false ordinals, flipped default flags, different spellings, wrong occurrence and a forged K2 result. For mutations that can alter the public wire, I tested the receipt alone, the wire alone and agreeing altered copies. The same-spelling decoys use real in-bounds slices at the other declaration to distinguish provenance from spelling alone.

## 4. Reports and the physical and byte assertions

`preserved_reports646 bytes q r` quantifies over every byte array, occurrence and report. The repaired-to-old proof strips the option binds and keeps the same first component. The old-to-repaired proof starts with an actual accepted old pair, recovers its authored source using C645 reverse, and applies `lift_known_answer646`. On the role branch that lemma proves both token reads succeed on the exact old producer release. Upper and no-consumer-wire cases return the identical payloads. The quantified report includes every field of `Report635`, rather than just its election. The runtime probe required the expected outcome and acceptance in both cycles for each of the six role controls and three upper controls. It also checked absent reports separately. [Spec §6.4](../../../spec/06-roles.md#L279-L289)

`public_role_physical646` is definitional equality of the propositions on the old and public wires. `RoleWireModelWritten643` requires recovery for each applicable seat, injective slots, translations in both directions between physical and solver assignments, and model equivalences including the anchoring hypothesis for recovered types. `recoverPhysical635` obtains the selected pair from the two actual inputs and the same seat's visits and demand sites. These fields are shared by both wires. Each accepted origin case recovers a nonempty identical physical pair, distinct actual endpoints and six written solver equalities. The probe restores the old four origin records and checks equality of the entire wire, which also covers fields outside the physical theorem.

`checked_role_public_bytes646` starts from the actually accepted `.role b l r`. Reverse gives `AnswerWritten646` for that exact triple. The theorem returns four bounds-and-slice obligations and four public row/site/default equalities. Thus the proof binds the public fields themselves to the verified receipts.

## 5. Forward and reverse

Forward first gets an old checked answer from the independent source judgment, then proves the two original leaf reads for its exact producer release. Reverse starts from equality to the new execution, recovers the predecessor accepted pair and its written source, then equates the reconstructed repaired pair with the pair submitted by the caller. Both directions use the same bytes and occurrence.

The [directions probe](probes/Directions.lean) applies the frozen theorem to two independently authored source witnesses available before execution. One is the exact original C645 audit file. The other is the existing C635 direct-right fixture with its written premises proved again at the C646 boundary. The probe obtains a checked pair from forward, applies reverse to that pair, and obtains a matching accepted C645 report by conservation. It also reduces the run to `none` in the kernel for an empty byte array, valid UTF-8 garbage and malformed UTF-8 at occurrence zero. In each case every claim is false, and forward would contradict that rejection if any source witness existed.

## 6. Build and replay

The [build driver](probes/build.py) used `elan run leanprover/lean4:v4.35.0` (Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with `-j 1 --trust=0 -DwarningAsError=true`. It enumerated 4,719 project modules in the focused dependency closure. It reused 4,695 modules after matching current source hashes and all object part hashes against the previous strict C645 audit manifest. All local dependencies of a reused module were themselves hash-checked and reused. The other 24 modules were built from source, including all ten I-132 modules. The C645 modules previously built without recorded object hashes were rebuilt. No build objects were written into the C645 clone.

The 23 published axiom queries and the traversal of 205 declarations across nine imported I-132 modules (including private and generated declarations) matched the published result. The independent kernel probe also reports only `propext`, `Classical.choice` and `Quot.sound`. A search over the focused Lean sources and independent probes found no `sorry`, `sorryAx`, `native_decide` or project axiom declarations.

| Published replay | Count | SHA-256 |
| --- | ---: | --- |
| C646 runtime | 25 | `291ce46c039a6605cd4ed450e4a2ca94fc5190e77d209c84ea88301519087be4` |
| C642 scope | 15 | `113537a8b856a510d27e3551605f2b5242870565c63ee26f796c53fb685bba4e` |
| C643 known-receiver | 15 | `927e6df5eac32880c8daa19ef0b8a88af780f35572dc7f4a6dcc166f81c0628e` |
| C645 runtime | 20 | `5643a4bdaca1303feccfd75fb8bd3f9254511c9c0855e410336af4bf80c4225e` |
| C635 compatibility | 43 | `8ab436d4c204f2fcf61ab6c87d77d1b555642fe0f3133104b148e2e65fde6e3b` |
| C640 compatibility | 12 | `f423a0a6bf8c0eafdbf1723097016d6d41bc1c7bc4f0cc94a00a388dbd04bc26` |
| C646 axiom log | 23 queries and one traversal | `4aa454f6d9d288f69f978d3b6f33f7e4c7dc36849d1060fa41508e4e9156170c` |

The C645 audit's own `replay.sh`, `Axioms.lean`, `Directions.lean` and `Runtime.lean` ran unchanged against its exact handoff snapshot. Their results match the supervisor replay in the C646 handoff, including the expected old invalid role origin. [C645 replay instructions](../supervisor-audit-2026-12-05-c645/README.md#8-strict-build-and-replay)

To reproduce from this audit clone, use fresh scratch directories. The cache option is optional.

```bash
audit=notes/design/supervisor-audit-2026-12-05-c646
scratch=.audit-c646-replay
mkdir -p "$scratch/proof" "$scratch/c645" "$scratch/published"
git archive 05bbe37f52f58305831269ec286a6bbb1dcde7cb lean notes/design | tar -x -C "$scratch/proof"
git archive e986b09c2005aa2ed7745cf231b24e82820d05ae lean notes/design | tar -x -C "$scratch/c645"
git archive 7b01da55e058ac2ba1af5e66bd414320294410c4 notes/design | tar -x -C "$scratch/published"
python3 "$audit/probes/build.py" "$scratch/proof" "$scratch/strict" \
  --c645-cache /home/momota1029/yulang-c645-audit-2026-12-05/.audit-c645/strict
bash "$audit/probes/replay.sh" "$scratch/proof" "$scratch/c645" "$scratch/published" "$scratch/strict"
```

The build manifest and logs for this audit are local to `.audit-c646/strict/`. Unchecked here were the whole Lake package, `verify-lean.sh`, Rust tests and the Yulang2 runtime.

## 7. Scope and findings

The outer quantifiers and report conservation range over arbitrary bytes and occurrence. Existence of an answer on the written side is conditional on the authored single-file, known-receiver fragment. It has an exact lexical and layout envelope, a single producer release and projection, two ordinary positions and the inherited producer head restriction. The C645 upper envelope keeps its same-name member and binary-impl restrictions. Non-ASCII identifiers, general syntax, unknown receivers, effect rows, and multi-file loading and visibility are outside the claim. The original-position guarantee concerns the four retained role type/body origin records. Shadow bookkeeping such as internal write positions keeps its inherited interpretation.

No functional or proof defect was found within that scope. Some public C646 declarations lack declaration docstrings, including `checkKnown646`, `public_role_physical646` and `scoped_known_original_role_holds646`. This is a documentation omission. The corresponding definitions and statements were checked directly.
