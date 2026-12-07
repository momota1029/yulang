# C679 focused verification manifest

- Live input: `integration/m1-final` at `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`, Lean subtree `2f04d99a36301dc5135cb54c0d37ccefd314a414`. I-143 spec blob `3855e212486e58fc5634796c3a7104d0a05e113b`. Standing/inbox: `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb` / `60f0ce5dea7a0040eab89713a45510101e0c282c`.
- Official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Verified 211 integration source blobs against the retained dependency manifest, then used the unchanged, previously verified dependency objects. Every new code module was rebuilt with the focused package; the registered aggregate entry points are append-only and were not built in full.
- Publication and source readback stages, in order: `f549d5fc6a636fd9e12090d493a0f5f1716e6d4a`, `cdbb1659cdea2a1bb908240c6016b43f07c26729`, `37411b7a011be9e072225d7fdd893ba9d69cbbd9`, `cef722e9b87d5ba2d61b34d6bf838be5a75aa9e5`, `81c69df01909f422e06bbe3cd1d0dd20cf3975c5`. Guarded-finish and final aggregate registration follow at `72288fe66aac8b7a8ed1ebd4e2fa869eac66b58e`. For each staged new Lean module, read the exact Git bytes and compared `git hash-object` before the replay. The aggregate files were also reread and checked to preserve their entire prior prefix.
- Focused build: `lake --no-ansi build --wfail Yulang.I143CombinedResume679 Yulang.I143NoFiniteProbes679 Yulang.I143UpperBridge679 Yulang.I143ComputationUpper679 Yulang.I143CapturedBounds679 Yulang.I143DeadChoices679`, exit 0, 248 jobs with the guard, 247 before that optional addition. No whole-package or `tools/verify-lean.sh` result is claimed.
- Strict replay on separate C679 objects: topological `lean -j 1 --trust=0 -DwarningAsError=true -o <fresh-object> <published-source>`; then the focused audits through `lake env` and the same strict flags. All 104 distinct named axiom reports in the replay transcripts are standard-axiom-only. Kernel `cbv` supplies the indicated actual Boolean equalities; `#guard` is a separate runtime control, not a kernel proof. No new axioms, sorry, or native_decide.
- Replay transcripts: [core objects](i143-c679-core-readback.txt), [actual positive cases](i143-c679-actual-readback.txt), [let, rigid and nested counterexample](i143-c679-late-readback.txt), [structured upper and previous controls](i143-c679-structured-readback.txt), [guarded rejection](i143-c679-guarded-readback.txt). The 9 older-AST controls include echo, nonfunction rejection, mixed pair and its mirror, strip/strip2, both, and one. They are tests of the scoped implementation, not a redefinition of the frozen C678 judgments.
- Actual large branch: one accepted runtime alternative, 2,369 declared clause-local slots before compaction and 13 after, true executable no-rigid check. The separate full `cbv` attempt on this branch ended with status 137 and is **not** part of the passed kernel checks. The independently typed original let witness and runtime controls passed; the standalone whole-let computation replay of the intermediate entry also ended with status 137 and is not claimed as a kernel proof. The nested-arrow counterexample **was** checked separately in the kernel.
- Later annotated application: ordinary `#guard` checks failure to normalize; `annotated_typed` is an independent Lean proof of the source's valid typing. The composed route leaves one universal and no normal form after 0,1,2,3,4 tested postpasses. This is an observation about these passes, not a theorem that symbolic normalization cannot solve it.

## Frozen predecessor blobs, checked on live branch

| Path | SHA-1 |
|---|---|
| `lean/Yulang/I143ResolvedCoreResume678.lean` | `ac2b3836cf4190e5fc4fe61af602e4f5654aa330` |
| `lean/Yulang/I142ResolvedCore677.lean` | `49a91212e6918ea5838889d31d14e542cee80506` |
| `lean/Yulang/I142ResolvedCoreSound677.lean` | `3803ee3b3731c65bced4f6027b51526eddeb56f4` |
| `lean/Audit/I143C678MirrorNext.lean` | `c86a0c8ec79dde394dc0aaa1e9251adf9fac639f` |
| `notes/handoff/dots-cycle-678.md` | `20c37db47b0435c5746d55ed53296e898fad1f36` |

## Staged sources/audits, including 39 Lean files before the final guarded-finish append

| Path | SHA-1 |
|---|---|
| `lean/Audit.lean` | `01528011b1b8be63e946f4b4dbd21f426ba9ec9d` |
| `lean/Audit/I143C679Core.lean` | `4b05561c74ba0b65ea45ccf3c3d1ee1a1f21bc5c` |
| `lean/Audit/I143C679DefaultBoundary.lean` | `7e23fd9d22a2010c24fd4ee831c2ab91a24e3c19` |
| `lean/Audit/I143C679Eta.lean` | `8c6ca9f8fa3fae79e4bc341e273b4fd62d10a85d` |
| `lean/Audit/I143C679Higher.lean` | `cb64b35f3a946b78f43ce08899099396acd505a8` |
| `lean/Audit/I143C679JoinAndDense.lean` | `d80042dcf783da534900f3191ba1a39fc9e41fb3` |
| `lean/Audit/I143C679LateRoute.lean` | `f0f5b42fe0a05d37a3f689747c08bac8687d7451` |
| `lean/Audit/I143C679LetWitness.lean` | `4e806e519dcd7a4db78ad837b26114c7bf7a1430` |
| `lean/Audit/I143C679LiveBoundary.lean` | `d4bcd0a1ea1f9630353ee9ab9ddbc16f3fe85216` |
| `lean/Audit/I143C679MultiRigid.lean` | `5bd3f9e4a41689530521ff38fe5915050e058409` |
| `lean/Audit/I143C679NestedActual.lean` | `54a22f1dea5684510e4c3b7c9db4dbefa25918b5` |
| `lean/Audit/I143C679NestedActualKernel.lean` | `614288fbfb2c3c43b2f02bdfde697d0de3c22ae3` |
| `lean/Audit/I143C679NestedArrowBoundary.lean` | `d3834e74fe96a835664a56f76f467c55d075be90` |
| `lean/Audit/I143C679PurePair.lean` | `9b3ca36b471d37ce06d5275fb7ca05a074a04e9d` |
| `lean/Audit/I143C679Regression.lean` | `dfdaaa80504c220f0e21a525a2fee0d30cf9a55d` |
| `lean/Audit/I143C679Rigid.lean` | `dc436bc7ec3f081e6ae8e2e3b1cbd108324abc7f` |
| `lean/Audit/I143C679UpperBridge.lean` | `de38ba9628618a7ac2994c3c0426689ee7e86cf5` |
| `lean/README.md` | `f54e299d845d3887c5b0924744f917e19b6ab609` |
| `lean/Yulang.lean` | `03876991a55a93788b4d2512122a9be778207538` |
| `lean/Yulang/I143ArrowJoin679.lean` | `3c4a2130bed8264682ab465519b3d31a9ff29002` |
| `lean/Yulang/I143CapturedBounds679.lean` | `aa9da9836037dbd21e8d39fbd782aa7fbb6caaa8` |
| `lean/Yulang/I143CertifiedRigid679.lean` | `9638c8e2e4b29bee09968323690feeb97b7ee660` |
| `lean/Yulang/I143CombinedResume679.lean` | `ba5192080759270e1e645784a2c37ba90a3148f3` |
| `lean/Yulang/I143ComputationUpper679.lean` | `64a747cf61c9c404c6556320f74b8d61e0f07b88` |
| `lean/Yulang/I143DeadChoices679.lean` | `1e2f58cc9be2f4dcb21d4f3ae49b8f25e1787aaa` |
| `lean/Yulang/I143DenseClauses679.lean` | `af233ba40a1a96049a898b8c8a37eb21239b7e18` |
| `lean/Yulang/I143JoinSplice679.lean` | `ac61a0c98501dc57bc23ab91d4132341cf2f3448` |
| `lean/Yulang/I143JoinTrees679.lean` | `e2e3039061293cf7b73ad35e2244f80d887e4188` |
| `lean/Yulang/I143LetEta679.lean` | `40315afa1af0c821ea63c83c81cf0d05e7c5bc2f` |
| `lean/Yulang/I143LetEtaTrial679.lean` | `d0cbd4380c39a20062af5aee19ebdab8455b61de` |
| `lean/Yulang/I143MeetExtrema679.lean` | `cfe24c83bc54df2b07a43ad8267d4b2cb3061011` |
| `lean/Yulang/I143MultiRigidFactor679.lean` | `6c84efd0315770c7848432ba8bb5e59de8d31d4c` |
| `lean/Yulang/I143MultiRigidTree679.lean` | `8320d52d28c2048fa834637758f0ae53876deddf` |
| `lean/Yulang/I143MultiRigidTrial679.lean` | `2b8ee2722168ba53283c7c6d5c286fbcd8ed8b29` |
| `lean/Yulang/I143NoFiniteProbes679.lean` | `cb61cf4e4c176ea4b9f99cd83ccf9307389e7515` |
| `lean/Yulang/I143PurePairLet679.lean` | `7c369f381984832e941292de14882d072a0f61d5` |
| `lean/Yulang/I143PurePairTrial679.lean` | `3484754c7933ec01a065575b2300949ce672cb4f` |
| `lean/Yulang/I143ScopedUpper679.lean` | `74a71ef8631f6c54caa6ebab37ad8fa13cc85582` |
| `lean/Yulang/I143StructuredUpper679.lean` | `d7ac6d1aa2cdc2b01b99c6b1ec52faf47f081ed0` |
| `lean/Yulang/I143UpperBridge679.lean` | `36d0d9fd16913689281f6c3083f168d8259e3d51` |
| `notes/design/i143-c679-actual-readback.txt` | `16789bb18f5dbf709bdc7343e0f7f7addc286b0d` |
| `notes/design/i143-c679-all-focused.txt` | `f1c8281cc25329964cd76eeb7c54974ce37142fa` |
| `notes/design/i143-c679-build-combined.txt` | `8287484f16d58634a516df384a6677fec299e1d0` |
| `notes/design/i143-c679-core-audit.txt` | `314f2eebbb7ff9544d30b0edc23e047f6cc7b20a` |
| `notes/design/i143-c679-core-readback.txt` | `0b4999f00b917d88d4b3c025bbdbd5bf6e5c1e7f` |
| `notes/design/i143-c679-eta-audit.txt` | `55b478e702f56890e686e30a9f062ae08e242e80` |
| `notes/design/i143-c679-focused-build.txt` | `6a1c4579027625da95be1f1ca84f060a04229c81` |
| `notes/design/i143-c679-higher-audit.txt` | `cc50042857daf6539417d07797424472569a010b` |
| `notes/design/i143-c679-late-readback.txt` | `bed71bab1e8931a51270a4e3aa05758bbbf8f35b` |
| `notes/design/i143-c679-late-route-strict.txt` | `a63e90e1bc300682e33d2371bee70193d5fb7f96` |
| `notes/design/i143-c679-late-structure-strict.txt` | `9bde9e3ffda64e890f6432cc0f34ecc97f8969b7` |
| `notes/design/i143-c679-let-witness-audit.txt` | `020473219067370a0e8164c1803ed882d61dbb77` |
| `notes/design/i143-c679-nested-actual.txt` | `b728a8a3acdac1fc8d532666fb414c0ca4fd0e1d` |
| `notes/design/i143-c679-nested-kernel.txt` | `56ae582d15ad6f05d8f2445af370ed701853de4b` |
| `notes/design/i143-c679-pure-pair-strict.txt` | `729726ce0a876d6688060a0f96de078494ad55e4` |
| `notes/design/i143-c679-rigid-strict.txt` | `d3d6072e29dfea2c9d08bdbafb335ee379d62591` |
| `notes/design/i143-c679-upper-bridge-strict.txt` | `9575c6e7f683e2ad3992277b5e9edafbc7ea4164` |

## Guarded-finish append and refreshed registry pins

| Path | SHA-1 |
|---|---|
| `lean/Yulang/I143GuardedFinish679.lean` | `2e523612549714c12e15e187d8a5b0ddb96a8a64` |
| `lean/Audit/I143C679GuardedFinish.lean` | `9734d2358fa2cde1bc927d180cedf6a3078b8738` |
| `notes/design/i143-c679-guarded-strict.txt` | `9479242a8d18b05368712c0ffcba5bc4c19f5353` |
| `notes/design/i143-c679-all-final-focused.txt` | `c53ef53314f62110449a46cc5bd87b9eea77eb46` |
| `notes/design/i143-c679-structured-readback.txt` | `ccaa68505e033cf82bc3b6697990677b89c7e33e` |
| `lean/Yulang.lean` | `3ac40c8f75f43da7a3d57d765889bbf72e5959d1` |
| `lean/Audit.lean` | `bf8a5f3bae0155176cc1143899f21bcc6e7f2dae` |
