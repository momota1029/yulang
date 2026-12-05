# Independent audit of I-127, cycle 640

2026-12-05. I audited the statement freeze at `817646a68f371d8ae2ec562d84e77eac7c789c96` and the proof at `1f929bacfe3d71417bdab1004793e75ba821fd28`. The timed origin fetch succeeded. I located the handoff at `8f7bd0a7baebabc6b867e3c93e1748931e33694d` with `git log`. The fetched dots tip `a328735b741ac0313ea37ea2e0e40985dfdff16b` has the same Lean sources and relevant fixture bytes as the proof commit. I read the [C640 handoff](https://github.com/momota1029/yulang/blob/8f7bd0a7baebabc6b867e3c93e1748931e33694d/notes/handoff/dots-cycle-640.md), [guard inventory](https://github.com/momota1029/yulang/blob/817646a68f371d8ae2ec562d84e77eac7c789c96/notes/design/i127-c640/inventory.md), [I-127 approval](https://github.com/momota1029/yulang/blob/2197e7882e950d81f9ace05bd89a9373511e7409/notes/plan/dots-inbox.md#L1516-L1537) at lines 1516–1537, and the [C635 audit](../supervisor-audit-2026-12-05-c635/README.md). The approval text is identical at its publication commit `925be4f375bcd783d2766d23c502b3f26c3442a0` and at the fetched integration tip `2197e7882e950d81f9ace05bd89a9373511e7409`.

| Check | Verdict |
| --- | --- |
| 1. Repair scope | Pass. Exactly the two approved parenthesizations. The freeze, old goals, old proofs and refutations are preserved. |
| 2. Premises and guards | Pass for the authorized release-prelude slice. The inherited producer witness carries byte-checked unique producer heads and ground release evidence. The consumer result and regular model are established by the conclusions. Fixed, nonconstant anchors admit both a model and a non-model. |
| 3. Proofs and fixtures | Pass. Both directions use the per-file graph and the actual §10.23 inference entry point. All four requested fixture theorems kernel-check and the two source files match the theorem inputs byte for byte. |
| 4. Strict build and controls | Pass. All 16 focused modules rebuilt, the axiom audit passed, and all 12 new, 43 compatibility and 14 independent runtime checks passed. |
| 5. Provenance | The named C640 proof and fixture declarations first appear in the C640 interval. They reuse older proof lemmas, and the C635 audit already recorded a kernel-checked proof of the same repair. Commit timestamps establish when the assembly was committed. |

No new defect in the frozen I-127 correspondence surfaced. The producer witness and the application boundary around standalone packet recovery are recorded below because they affect how the result can be used.

## 1. Frozen scope

I extracted the `def` bodies from the Git blobs. `verify-scope.py` removed one opening and one closing parenthesis around each of the two model equivalences, restored the old B name and compared the result to the original I-126 freeze. The normalized diff was empty, including whitespace. The new combination is exactly `ScopedWrittenOnlyMultiI126635 ∧ ScopedPhysicalModelBridgeI127640`. The new freeze file is blob `798302c2681ff0da3f49cfc9c6a45b4cc67485a1` at the freeze, proof and handoff commits.

| Preserved declaration or file | Blob |
| --- | --- |
| Old A in `I126Raw635.lean` | `dbd3c6ee5b92638f09db9a4998b15b1e9d133a50` |
| Old B and combined goal in `I126Physical635.lean` | `d7f50b3e3a0cfb56decfc93ed9442b9d6866aecf` |
| Both refutations in `I126ScopeRefutation635.lean` | `045cefd1324f59fd5d287f0bed4608088514ff03` |

Every existing Lean, spec and relevant fixture blob is preserved from the audited C635 proof checkpoint `a5accde681374ffd9c5102865dc38f7994887a53` through the C639 baseline and the C640 freeze, proof and handoff. That covers the earlier frozen Lean goals tracked by the C635 audit and the C635 proof of A. The A phase iff in `AnswerWritten635` is already grouped, and the A forward and reverse implications are separate conjuncts. B's recovery iff is scoped within `∀ pair`, its injectivity ends in a conjunction, and both transports end in existentials. The checking relations and the old A/B conjunction introduce no additional implication/iff binding issue.

## 2. Premise inventory

The declarations are in `Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi`. B takes the guards below in order. The combination adds no premise of its own.

| Guard or quantified input | What it constrains |
| --- | --- |
| `bytes q c w` and `check635 bytes q c w = true` | The original bytes and consumer occurrence identify the run. `check635` compares the **entire** claimed report/wire with `decodeTrial bytes >>= fun f => run635 f q`. This recomputes the producer release, argument read and fresh graph, both inputs, all visit and body records, election and optional projection phase. A caller can present these fields only as claims subject to exact replay. |
| `CanonicalMulti bytes q f` | The authored file must emit the same UTF-8 bytes and contain the same numbered consumer call. The lexical premises cover row, recursion, producer call and consumer tokens, and the header partition distinguishes binary and legacy roles. |
| `RawAuthored635 f p x l r`, projection and release | `ProjectionWritten` identifies the written projected RHS by row, output ordinal, binder and member. `RawProducerWritten` checks the written singleton seed/tag, root and leaf declarations, two named scopes, signature, output name/tag and body/default rules. Its `RawType`, `RawReads`, `RawAgreement` and `RawPlacement` premises constrain the retained ground release against those declarations. |
| `RawAuthored635`, call and declaration lanes | The recursion use, annotation, one released recursive operand and one enum operand, and both `WrittenShape` facts come from the two actual arguments. Producer and consumer methods and role lanes are separated. `WrittenDecls635` checks each binary impl's role, two heads, distinct variables, written body/default and output form, where arity, named member and Paterson condition. Consumer eligibility, K2, election and projection reach are absent from these ingress conditions. |
| `j`, `pair` and `AuthPhysical635 f l r j pair` | `j` is arbitrary. Recovery iff independently checks a row's written impl and role, two ordered head patterns and both non-miss visit relations, then exact packet identity with the two ports and head sites. This is local, byte-derived eligibility, including seats that return K2. The proof derives physical slots and edges from the packet. |
| `v s` and `PhysicalAssignment635 pair v s` | Arbitrary source and solver valuations satisfy `∀ r i, s (pair.slot r i) = v (pair.key r i)`. These eight same-key correspondences contain no actual-to-demand or endpoint-to-anchor equality. Injectivity and both transports are conclusions. |
| `inputMeaning demandMeaning` and `ShapeAnchored635 pair v inputMeaning demandMeaning` | The functions are universally quantified. The two anchor equalities per position tie them to the exact input site and the exact owner, role row and head site. The guard leaves actual and demand values free. Neither `RecoveredTypes635` nor `Models` occurs in it. |

A's forward implication takes the canonical file and written relations and produces a checked report/wire. Its reverse implication takes a checked pair and reconstructs the canonical and written relations. In both directions `AnswerWritten635` is a conclusion. It covers the original ports, no match / K2 / selected / ambiguous classification, and phase availability. B's per-seat eligibility condition is a conclusion of packet recovery and the premise only of the subsequent packet-specific clauses.

The inherited producer witness is substantive. `RawProducerWritten` requires `SoleHead f (.root f.producer.method) x.root`, and each `RawLeafWritten` requires `SoleHead f (.child w.role seed) l.row`. These are unique producer candidate matches expressed as predicates on the written declarations. The producer execution iff already identifies existence of that prelude with successful producer replay. An absolute ban on producer candidate or success witnesses would fail for both A and B. The approved two-parenthesis repair preserves this I-126 boundary. Consumer decision evidence exists only as fully replayed claims or as conclusions, and the solver's satisfying valuation is never supplied as a premise.

`AnchorProbe.lean` tests the direct-right fixture's recovered row-12 packet through the composed theorem. Both interpreter functions use `any` at position 0 and `never` at position 1. The first assignment gives all endpoints and anchors at each position that position's value. The probe derives `Models` via the anchored iff and recovers `RecoveredTypes635` in the reverse direction. The probe changes only the position-1 actual value, at physical slot 0, from `never` to `any`. The same interpreter functions still satisfy `ShapeAnchored635`, and `PhysicalAssignment635` still holds for the transported valuation. The inequality `any ≤ never` fails, so the anchored iff also excludes the mutated assignment from `Models`.

## 3. Proofs and real files

`physical_model_bridge_i127_holds640` assembles the existing recovery iff, injectivity, both transports, and the two guarded model iff lemmas. `physical_recovery_from_bytes635` uses the canonical decoder and whole-pair checker to recover the exact input list and visit tape. `physical_recovery_exact635` proves both directions against the independent written relation, including the matching demand sites. `physical_graph_models635` transports the valuation onto the packet's eight slots. `anchored_physical_graph_models635` substitutes the site interpretations and composes with the unanchored iff. `written_and_physical_i127_holds640` pairs unchanged A with this B.

For each position, `physicalEdges635` generates three ordinary equalities, actual-to-demand, actual-to-input-anchor and demand-to-head-anchor. Each carries the recovered input span. `compileInputs` emits both inequality directions for each equality. `solveWrittenInputs` calls `TypeConstraintInference.infer` on that compiled graph, and `written_position_solver_holds631` invokes `TypeConstraintInference.infer_models_exact` on the same graph. The §10.23 result therefore applies to 12 directed constraints with slot orders derived from each file's actual endpoints. The independent runtime probe checks every compiled edge and source span for both orderings.

| Theorem | Fixture verification |
| --- | --- |
| `nested_repaired_b_replays640` | The literal `nested-original.yu` matches `Nested631.file.emit.toUTF8`. The theorem recovers row 12 and validates the all-`any` valuation via the repaired anchored iff. Actual slots are 0 then 1. The byte replay elects row 12 and preserves `some none` phase. |
| `direct_right_repaired_b_replays640` | The literal `direct-right-recursive-endpoint.yu` matches `directRight635.emit.toUTF8`. The theorem recovers row 12 with actual slots 1 then 0, preserves K2, and validates the all-`any` valuation. |
| `nested_counterexample_is_scoped_out640` | The old alien assignment fails transport from the all-`any` valuation. Pulling that same assignment back along the packet's slots satisfies transport and still fails both the physical equations and the solver model condition. |
| `nested_altered_shape_anchor_is_outside_guard640` | With a valid all-`any` assignment and model on the same nested packet, interpreting the input site as `never` fails the anchor guard. |

## 4. Strict verification

The proof checkout was clean at `1f929bacf`. I ran `python3 .audit-c640/build-independent.py` from the audit clone. It rebuilt all 11 I-126 and 5 I-127 modules in a fresh object directory, using Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) with `-j 1 --trust=0 -DwarningAsError=true`. It reused 4,668 prerequisite objects from the C635 strict build only after checking each prerequisite's source SHA-256 and transitive source closure. The source scan of the focused modules found no `sorry`, `admit`, `native_decide`, `sorryAx`, `ofReduceBool` or direct axiom declaration. The 11 published axiom listings replayed byte for byte. The transitive environment audit checked 337 I-126 and 20 I-127 declarations across two imports, including private/generated declarations and each runtime entry point. Lean checks the two runtime modules separately because both export `main`. This audit and the independent Lean probe found only `propext`, `Classical.choice` and `Quot.sound`.

`bash replay-published.sh` in `.audit-c640` ran the two runtime entry points under the same flags. Their 12 new and 43 compatibility PASS lines match the committed logs byte for byte. The 14 additional checks run by `bash run-probe.sh RuntimeProbe` cover both exact graphs and spans, a one-byte extension, deletion of the row-12 seat, a forged miss at position 1, and a forged role row. That final control shows an important boundary: standalone `recoverPhysical635` reads `s.roleRow` from the supplied wire, so altering that field alone still returns a packet with the fabricated role row. `check635` rejects the forged wire on both files, which keeps it outside the frozen bridge.

The audit covers the scoped fragment with one producer release, two ordinary input positions and the existing projection phase. It leaves the full Lake workspace, Rust, general type interpretation, and role-priority and K2 semantics outside this verification.

## 5. Provenance

| Commit or event | Time on 2026-12-05 JST |
| --- | --- |
| Previous supervisor audit, `2197e7882` | 08:31:44 |
| C640 start commit, `8ccd74d2` | 08:33:09 |
| C640 freeze, `817646a6` | 08:34:16 |
| C640 proof, `1f929bacf` | 08:35:42 |
| C640 close and handoff, `8f7bd0a7` | 08:36:51 |

Author and committer timestamps agree for all five commits. The handoff records 08:33:01.643 to 08:36:49.116 JST, a span of 227.473 seconds (3.79 minutes). The proof commit is 86 seconds after the freeze and 69 seconds before the close commit. The new theorem and fixture declarations first appear in that proof commit in the available Git history. The underlying recovery, transport and solver lemmas were previously published in C635. Before C640 started, the C635 audit had also recorded an independent kernel-checked proof of the exact two-parenthesis repair, its conjunction with A, and application of recovery to both fixtures. C640 committed the named assembly and fixture proofs within the reported cycle by applying the previously published lemmas. Git timestamps do not date private drafts or Lean executions. The handoff includes a build readback log, and this audit establishes that the committed proof builds independently.

The probes, fresh focused build objects and logs are under `/home/momota1029/yulang-c640-audit-2026-12-05/.audit-c640/`. Under `independent/`, see `scope.log`, `fetch.log`, `build.log`, `inputs.tsv`, `published-axioms.log`, `AxiomsWithNewRuntime.log`, `AxiomsWithCompatRuntime.log`, `AnchorProbe.log`, `runtime-new.log`, `runtime-compat.log` and `RuntimeProbe.log`.
