# Independent audit of I-130, cycle 645

2026-12-05. Audited the [freeze](https://github.com/momota1029/yulang/commit/968f0a6cc9cfde8438a62c73f2f05c7514d4e32d), [proof](https://github.com/momota1029/yulang/commit/f6840f54b2b679a3a45018328a6350d2c7992570) and [handoff](https://github.com/momota1029/yulang/blob/e986b09c2005aa2ed7745cf231b24e82820d05ae/notes/handoff/dots-cycle-645.md) in a fresh clone. The 20-second origin fetch timed out. The read-only fallback supplied the handoff from `refs/fuzukue/watch/work/dots-main` and the cached origin integration ref at `355e7c0efd121a4fb3a0dede1512ab98344c9571`. The tested tree is the detached handoff, with the audit committed separately on integration. I used the integration spec and inbox for the requested behavior. [I-130](https://github.com/momota1029/yulang/blob/355e7c0efd121a4fb3a0dede1512ab98344c9571/notes/plan/dots-inbox.md#L1571-L1594) · [C643 audit](../supervisor-audit-2026-12-05-c643/README.md) · [C645 guard inventory](https://github.com/momota1029/yulang/blob/e986b09c2005aa2ed7745cf231b24e82820d05ae/notes/design/i130-c645/guard-inventory.md) · [proof notes](https://github.com/momota1029/yulang/blob/e986b09c2005aa2ed7745cf231b24e82820d05ae/notes/design/i130-c645/proof.md)

| Point | Verdict |
| --- | --- |
| 1. Freeze discipline | Pass. The frozen C645 statement and its two supporting modules retain their blobs through proof and handoff. Earlier frozen work is intact. |
| 2. Premises | Pass within the declared fragment. Bytes and occurrence are the inputs. Source evidence is constrained by those bytes. The I-128 written producer unique-head condition remains. |
| 3. Fix A | Pass. The original collision reaches a use-site ambiguity with both declaration positions and no consumer wire or role tier. The declarations pass preflight together. |
| 4. Fix B | Pass on both requested upper routes and two independent UTF-8 variants. **Remaining defect:** a call admitted on the role route can still publish wrong original type and body origins in its retained release. |
| 5. Fix C | Pass. Both scope restrictions appear in the frozen source judgment, inventory and handoff. Both original C643 controls confirm the stated boundary. |
| 6. Old proposition | Dot's assessment is accurate. The three old accepted pairs have witnesses under the old proposition. Its upper conclusion lacks the ambiguity and original child-site obligations. |
| 7. Both directions | Pass for the frozen quantifiers. A kernel-checked authored positive witness exercises both directions. A kernel-checked empty input excludes every accepted claim and every source witness. |
| 8. Strict verification | Pass. Lean 4.35.0 built 13 modules with strict flags and reused 4,695 hash-checked dependencies from the previous strict audit. The 20 + 15 + 43 + 12 replay results match their published logs. Independent claim mutations and axiom checks ran. |

## 1. Freeze and inherited material

The goal file `GeneralDeclarativeI65I74SurfaceA2I130Goal645.lean` is blob `12f9c34e64b3479894e2313e383ba60e7b5a4061` at all three C645 checkpoints. `Original645` and `Repair645` were also added at freeze and have no later diff. The proof and handoff are descendants of the freeze. The proof adds proof modules, checks and evidence. The handoff adds the report and updates the heartbeat.

I compared all 13,934 pre-existing paths under `lean/`, `spec/` and the C635/C640/C643 evidence directories at the C643 proof with the C645 handoff. Every inherited path keeps its blob and mode. The C643 goal remains `166dcc1df303850483babadd017f00ffdce19742`. The old A and B statements retain `dbd3c6ee5b92638f09db9a4998b15b1e9d133a50` and `d7f50b3e3a0cfb56decfc93ed9442b9d6866aecf`. The old scope-refutation module remains `045cefd1324f59fd5d287f0bed4608088514ff03`. C645 makes no spec change.

## 2. Guard-by-guard review

The Lean names in this section are in `Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi` or its `I125Upper643` child namespace. `ScopedKnownOriginalI130645` quantifies over `bytes q`. The forward antecedent is `SourceWritten645 bytes q src` for each source witness. The reverse antecedent is `checkKnown645 bytes q r w = true` for each offered report and wire. The latter compares the entire pair with the deterministic run.

| Runtime guard or output | Source condition or answer obligation |
| --- | --- |
| UTF-8 decode, lexical checks, exact re-emission, requested spelling and occurrence | `ScopedMethodWritten643` ties `d.emit.toUTF8` to the full bytes, requires `d.Lex` and `WrittenUpperMember`, and ties `q` to the actual final call row plus the companion block when present. `CanonicalMulti` characterizes the original prelude with just the final receiver substituted for its legacy reader. The older role branch uses canonical original bytes directly. |
| Upper member and nominal owner, field, enum, constructor tag | `WrittenUpperMember` checks the declaration and constructor label, nominal owner, and field type. `UpperCoreWritten.nominal` uses `ConstructorWritten` for name freshness and the uniquely written enum/tag. The structural branch has one authored lambda field. |
| Same name at the two first-tier declaration sites | `FirstTierCollisionWritten645` compares the authored field label with the request. In the already matched companion envelope `AnswerWritten645` also requires the companion name to equal the request, two respective declaration sites containing the exact spelling, the call occurrence and `.noConsumerWire`. The non-collision upper answer requires the complementary condition. |
| Producer/consumer lanes and declaration checks | `GroundLanesWritten` separates method spellings. `WrittenDecls635` covers unique role lookup, the matching method name, binary arity, distinct head variables, body/default declarations, where-role lookup, arity, Paterson and associated outputs. `UpperFileScope645` exposes the all-binary-impls restriction explicitly. The upper static check discards its declaration-local `getBody` metadata after testing presence. |
| Recursive operand, binding, annotation and occurrence | `UpperUseWritten` checks the actual direct, list or record-wrapped operand and released binding. `WrittenRecUse` checks the authored recursion and the annotation agrees with the producer's output name. The adapter's synthetic receiver supplies no evidence about the actual operand. |
| Producer release and projection preflight | `RawProducerWritten`, `RawLeafWritten` and `ProjectionWritten` constrain one authored release and projection. `SoleHead` on the root and the two producer leaves is the retained I-128 condition. The leading legacy prefix bounds the selected root and two impl rows. The default holder declaration can lie later. The graph and release calculations are outcomes of preflight. |
| Type/body branch and original token positions | `LeafTypeWritten645` / `LeafBodyWritten645` tie each token to the selected leaf's written impl and corresponding role. Omitted outputs/body justify defaults, while an explicit output/body comes from its impl. The existential `ProducerOrigin` and internal `UpperWire` are in the answer. The public receipt checks the declaration index, exact half-open site, spelling and default mark. `OriginalTokenBytes645` requires a nonempty in-bounds slice equal to the spelling's UTF-8 bytes. |
| Public release and read | `RetainedOriginsWritten645` covers both type and body receipts for both leaves and the original read use. `publicUpper645` relates the exact public wire to the internal producer and those receipts. The read grant uses the actual argument token. The producer's internal projection, write/tape coordinates and solver identifiers retain their inherited interpretation. |
| Role dispatch and role claims | `NoCoreUpper` excludes an existing same-name structural field in the older grammar. `RawAuthored635` checks its two written operands, declarations, recursion, producer and projection. Election, K2, no-match, return and the physical model correspondence are in the answer for the exact role wire. |

No extra witness gives the consumer candidate list, chosen winner, K2 verdict, solved model, default-use bit or span. The source relation uses authored syntax and written conditions. It does contain the explicitly authorized producer unique-head evidence. The old role answer includes a model correspondence and a recovery operation in its conclusion.

## 3. Fix A and the original collision

I copied and hash-checked the observed C643 files from its local `mutations/` directory before replay. The collision and two moved defaults happen to be byte-identical to dot's reconstructions. The two scope fixtures differ and were replayed from the originals.

On [the original collision](fixtures/companion-field-and-method-share-name.yu), both declarations pass `nominalConstructionOK`, `checkStaticDecls` and `preflightUpper645` together. The exact result is `.upperAmbiguous 17 ⟨18,22⟩ ⟨47,51⟩` paired with `.noConsumerWire`. Both spans decode to `view` at their respective declarations. The runtime path reaches the collision arm after the producer preflight and before `tellUpper`. It cannot call the role arm. `collision_no_consumer_wire645` proves the same branch result from the written collision and successful preflight.

Swapping the positions, substituting the receiver literal's field label position, moving the occurrence, reusing the old companion winner, and attaching a wire to the ambiguity all fail. Renaming just the field and the constructor label restores the distinct companion winner. The only new collision check is at dispatch. Spec §2.5 applies its duplicate-definition rule to names created in the merged companion module. The field is part of the struct, while §5.8, §6.4 and §10.5.3 govern the call. [Spec §2.5](../../../spec/02-declarations.md#L220-L239) · [Spec §5.8](../../../spec/05-effects.md#L225-L231) · [Spec §6.4](../../../spec/06-roles.md#L279-L289) · [Spec §10.5.3](../../../spec/10-inference-core.md#L232-L237)

## 4. Fix B, including the role-path finding

The independent probe locates each token from a unique literal anchor in the original file, measures UTF-8 byte lengths, and decodes each returned slice. Each upper replay checks four declaration tokens, the four public child spans and the public argument grant. Default versus explicit selection follows the omissions in spec §6.1. Both original late bodies sliced at the old positions are invalid UTF-8. [Spec §6.1](../../../spec/06-roles.md#L15-L29)

| Fixture | Old type → original type | Old body → original body | Original read |
| --- | --- | --- | --- |
| [Original field](fixtures/upper-field-wins-late-default-holder.yu) | `[800,805) → [797,802)` `azure` | `[865,876) → [862,873)` `"既定右"` | `[1011,1019)` |
| [Original companion](fixtures/upper-companion-wins-late-default-holder.yu) | `[877,882) → [880,885)` `azure` | `[942,953) → [945,956)` `"既定右"` | `[1093,1101)` |
| [Unequal-length field variant](fixtures/field-late-utf8-length.yu) | `[842,855) → [839,852)` `sapphire_long` | `[915,939) → [912,936)` `"既定𠮷—café🐾"` | `[1074,1082)` |
| [Unequal-length companion variant](fixtures/companion-late-utf8-length.yu) | `[921,931) → [936,946)` `cyanmedium` | `[991,1006) → [1006,1021)` `"右𝄞 とé"` | `[1170,1178)` |

The variants change type and body byte lengths, include multibyte characters in earlier blocks, and change the companion prefix length. The checker rejects shadow positions in the receipt, in the public wire, and in both. It also rejects a shifted token, an altered declaration index, a flipped default flag, an altered spelling and a fake read grant at the producer's binding declaration, even though that declaration spells `prepared` too.

**The original-coordinate guarantee is limited to the upper branch.** In [the role variant](fixtures/role-late-default-holder.yu), the first operand is an enum literal and the second is the ordinary record-wrapped recursive read. At occurrence 16, `runKnown645` returns `.role` with election `.kept 12` and an accepted role wire. It reports the right type at `[800,805)` and the right body at `[865,876)`. The latter slices invalid UTF-8. The original tokens are at `[797,802)` and `[862,873)`. The read grant uses its original argument site. Correcting just the two wrong child sites makes `checkKnown645` reject the role wire.

`run635` builds the retained release with `produce f.shadow p`. `runKnown645` sends the role wire through unchanged. In the `.second` arm, `AnswerWritten645` delegates directly to `MethodAnswerWritten643` and carries no `RetainedOriginsWritten645` obligation. This is an inherited gap in original-file provenance on a call within the role fragment. The four upper cases establish the requested upper repair. A cross-route reading of I-130 B still fails. Closing that gap would require an original-role release-origin relation and a public role wire with rebuilt origins, while preserving the election and physical bridge. The frozen C645 theorem holds with the inherited role conclusion.

## 5. Fix C

`UpperFileScope645` explicitly requires `WrittenUpperMember d` and quantifies over every `f.rows[j]? = some (.impl v)`. Each such row must find the same named binary role, whose method is exactly `d.request`. The inherited static relation supplies uniqueness and the other local checks. On [the original unrelated-impl file](fixtures/upper-unrelated-visible-impl.yu), every individual `checkStaticDeclAt` succeeds, `ownUpperMember` succeeds, and `validMultiArities` rejects the file.

The matcher parses [the original missing-member envelope](fixtures/companion-requested-member-missing.yu). Its prelude passes the static declarations, while `ownUpperMember` fails and the original extended bytes cannot be decoded by `decodeTrial` as an old role file. Both fixtures yield `none`, so neither can have a source witness under the forward implication. Both restrictions concern theorem coverage of the file fragment. The theorem and documentation leave language-wide declaration validity and general visibility outside that claim.

## 6. Status of the old proposition

The original collision passes `checkKnown643` with the companion winner. Both old moved-default pairs pass with the shadow-origin release sites. The old upper branch requires `c = tellUpper d q` and `ExactUpperRetained`. That retention relation uses `ExactRelease f.shadow z w.release` and `ExactRead f.shadow z w.rawRead`, with separate equations for the relocated graph sites and the written `originalUse`. It has no same-tier collision branch and no requirement that the retained child-origin sites denote the tokens in the original file. The old reverse implication gives a written witness and the old answer relation for each accepted pair. [Directions probe](probes/Directions.lean)

The original fixtures refute stronger readings about upper priority and child-origin sites. They satisfy the actual C643 obligations. The new role-path example likewise exposes a missing obligation in the actual C645 role conclusion.

## 7. The two directions

In the upper forward proof, `upper_written_preflight645` builds from the authored source. `upper_variants_outcome645` splits on the written collision. The collision gives the exact diagnostic pair. The distinct case derives four authored receipts and the actual read span by the original-byte splice lemmas, then obtains exact replay. Reverse starts from equality to the run, recovers source evidence from preflight, and identifies the independently constructed answer with the very pair that was accepted. The role proofs transport both directions of C643 and its I-127 physical bridge for that same wire.

The independent [directions probe](probes/Directions.lean) constructs a source witness for the C635 direct-right file using canonical emission, written facts and constructor disjointness. It derives an accepted pair directly from forward and feeds that exact pair to reverse. It separately proves the empty-file run is `none` by kernel reduction, proves every offered pair fails, and applies forward to exclude every source witness. Runtime compares the positive file with the authored emission and rejects the positive pair at a wrong occurrence. The full positive parser computation was exercised by Lean runtime, with the two implications checked by the kernel on the authored positive witness.

## 8. Strict build and replay

`elan run leanprover/lean4:v4.35.0` reports Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [build driver](probes/build.py) built all 11 I-130 project modules and both I-130 audit modules with `-j 1 --trust=0 -DwarningAsError=true`. It enumerated 4,708 project sources in the focused closure, including compatibility runners. For each of the 4,695 reused modules, the current source SHA-256 matches the prior strict C643 manifest, every local import is also hash-checked, and the copied object SHA-256 matches the C643 audit object's SHA-256. This run rebuilt the new modules. It used the previous strict build for unchanged dependencies.

The 38 published axiom queries replay byte-for-byte. The independent [axiom probe](probes/Axioms.lean) checks the transitive axiom sets of 408 declarations across the 11 I-130 project modules and the runtime module, including private and generated declarations. Its union contains only `propext`, `Classical.choice` and `Quot.sound`. The full focused-source scan found no `sorry`, `sorryAx`, `native_decide` or axiom declarations. The directions probe prints only allowed axioms.

| Replay | Count | SHA-256 |
| --- | ---: | --- |
| C645 runtime | 20 | `5643a4bdaca1303feccfd75fb8bd3f9254511c9c0855e410336af4bf80c4225e` |
| C643 runtime | 15 | `927e6df5eac32880c8daa19ef0b8a88af780f35572dc7f4a6dcc166f81c0628e` |
| C635 compatibility | 43 | `8ab436d4c204f2fcf61ab6c87d77d1b555642fe0f3133104b148e2e65fde6e3b` |
| C640 compatibility | 12 | `f423a0a6bf8c0eafdbf1723097016d6d41bc1c7bc4f0cc94a00a388dbd04bc26` |
| C645 published axioms | 38 queries | `46853ddbe69d4cd8fc9dfd7149cf5d98b7f326d66367d0318fa83fae9a04d1a7` |

The published C645 and C643 replays include the C642 Visit election and both K2-order controls. The audit's own fixtures include the byte-for-byte C643 originals and the new controls. From the audit clone root, using a fresh build directory:

```bash
audit=notes/design/supervisor-audit-2026-12-05-c645
git worktree add --detach .audit-c645/handoff e986b09c2005aa2ed7745cf231b24e82820d05ae
python3 "$audit/probes/build.py" .audit-c645/handoff .audit-c645/strict \
  --c643-cache /home/momota1029/yulang-c643-audit-2026-12-05/.audit-c643
bash "$audit/probes/replay.sh" .audit-c645/handoff .audit-c645/strict
```

The build driver also supports building the focused closure directly from source with the cache option omitted. The build manifest, strict compiler output and replay logs are local to `.audit-c645/strict/`. Whole-package Lake, Rust and full-language diagnostic rendering were outside the audit.
