# I-143 C680: focused verification manifest

- Starting work branch: `61c15daf60657fd4655284fa5165d0b636abb559`.
- Integration: `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`; lean tree `2f04d99a36301dc5135cb54c0d37ccefd314a414`; full tree `97c77d08d9ad642cb77dff9f6e6ff6319ceb9a98`.
- Standing blob `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`; inbox blob `60f0ce5dea7a0040eab89713a45510101e0c282c`. No new or STOP direction at the post-work read.
- C677 actual source `49a91212e6918ea5838889d31d14e542cee80506` and soundness `3803ee3b3731c65bced4f6027b51526eddeb56f4`; C678 contract/first resume `ac2b3836cf4190e5fc4fe61af602e4f5654aa330`; C679 Combined `ba5192080759270e1e645784a2c37ba90a3148f3`. Fixed definitions and previous proofs were not edited.
- Lean release `4.35.0` (official commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`). Rechecked 211 reused integration source Git blobs; no mismatch. Dependency objects are the retained verified layer, not a fully clean integration/published branch rebuild.
- Focused object build per file: `lake env lean -j 1 --trust=0 -DwarningAsError=true -o <fresh object> <module>.lean`. Each audit uses the same strict options with no output object. 22 fresh module object builds, 18 audit source runs and 139 distinct axiom prints across seven replay groups. The audit outputs use only the standard allowlist `propext`, `Classical.choice`, `Quot.sound`. Runtime `#guard` checks are separately labeled in the audits and not counted as kernel equalities. All seven replay groups ended PASS. A temporary focused root also imported all 22 new modules together and checked the latest resumption, rejection and packet declarations (not the repository-wide aggregate). [Combined replay output](i143-c680-replay.txt).
- Each new source and associated strict audit log was fetched from its published pin using the GitHub app, compared byte-for-byte and by Git blob SHA. Replay used those fetched sources, fresh C680 objects, and no compile outputs from the initial C680 work directory.
- No full `lake build`, full `tools/verify-lean.sh`, hosted CI result, or Rust run is claimed. The whole package and aggregates are not assumed to build. The combined end-to-end `cbv` of the old three-axis rejection plus retry reached its 430 s time limit (exit 124); its actual outer outcome is checked by runtime guards. The new retry's complete result readback, the old preprocessing branch classification, and the latest real deadline counterexample were kernel-checked separately. A `decide +kernel` experiment on the combined assertion failed to reduce it; the failing scratch file is not published.

## Publication batches

- `2634f07fbf3919d99dbc78ebabcdf13faaa3025f`: one-axis annotation capture and exact checked resumption.
- `4ef3d72985fb8fe62e15f448a543256920e59b2e`: distinct/repeated axis split, actual free controls, observation relation.
- `a2ee2dccbee81ab0ac010392eb937a4d513fcfcf`: false-rejection recheck, shape/lattice controls, one-axis atom.
- `36981fc66408278233e46781b56977ca1126b9e4`: certified contradiction exit, retry readback, shared symbolic packet.
- `e29ba9b5c905c72102b9c4e391047357242ea5e3`: actual arity reduction, counterexample, old preprocessing audit.
- `089bacdf7e0e67b6f096c2df32e139428356725d`: computable finite-sampling witness.
- `3d564b7caf0ba17daad8483fa41e3d1a6bcd982e`: observational bound for the compacted domain.
- `bb369534f943eb3c8ab4b70a70e7c531890b41bd`: frozen solver layer counters.
- `dcdca7f8819b9d3f6198b64de79944672560e08b`: frozen failing-edge diagnostic.

The terminal report and append-only aggregates follow these code pins on `work/dots-main`. Non-force leases were used. All code and audit paths below are new in C680.

## Read-back Git blobs

- `7a9f24dc84bb8270e2ec7bcd14804175eab8f1d4` `lean/Audit/I143C680Annotated.lean`
- `3d4d1b847d65d02620df227556665f5653993055` `lean/Audit/I143C680Axes.lean`
- `edfa5b19de9dff5e536bf11cf98fdac177f982a8` `lean/Audit/I143C680CheckedContradiction.lean`
- `6425961166475ae2d2ae52887b29c9e40f5dca94` `lean/Audit/I143C680CompactObservation.lean`
- `dfecfefa1abcb78ba5a5220da47eec0111aaeede` `lean/Audit/I143C680DeadlineCounterexample.lean`
- `2548899f267491dab1d270c1953fd43307b6774f` `lean/Audit/I143C680Diagonal.lean`
- `75f16c98eaccf7fb240b7493533a17144013c6b8` `lean/Audit/I143C680FreeAxis.lean`
- `24dba778ed4719b8a8f632500ecd6bfb64493173` `lean/Audit/I143C680FreshWitness.lean`
- `8e710c199f0f4951be8c20e85ac27459bbc8572f` `lean/Audit/I143C680FrozenFailure.lean`
- `84e728b495b034cd3986a565421217df209c4e81` `lean/Audit/I143C680FrozenWorklist.lean`
- `f08944eb5215151fd914f3a49848a0228d359195` `lean/Audit/I143C680LatestCounterexample.lean`
- `4b14e511427ccf3fe773ea4d695d3bc48a3eea3e` `lean/Audit/I143C680Lattice.lean`
- `5483c09cb604ce4f3dd0b0ce34ab41d9796ce414` `lean/Audit/I143C680OldRoute.lean`
- `1fe0ede258500b7e45687a19b33481ad83ee05ec` `lean/Audit/I143C680RecheckKernelReady.lean`
- `b59f2192616f5de238c680931cb6179c4b6fefbb` `lean/Audit/I143C680RecheckRuntime.lean`
- `8b6e992fd0b55e4d665908b24bf80b507d15f6fd` `lean/Audit/I143C680RepeatedPartial.lean`
- `a5af65c73e3e42618e5bd99d70093ad037578588` `lean/Audit/I143C680RepeatedResidual.lean`
- `ac17006d20345f7f73ad65c5044ed37715b5ab2c` `lean/Audit/I143C680SharedSandwich.lean`
- `159ed0319ff82d4c1bdc7efae1c8746682fdfd7b` `lean/Yulang/I143AnnotatedFamily680.lean`
- `7e9de30e4daf5e5f10bef8995dbeecfad9dbe161` `lean/Yulang/I143AxesUpper680.lean`
- `430a45552c4a8098b6f427b22ddad73115920f3c` `lean/Yulang/I143AxisDichotomy680.lean`
- `903788be5cada58df28805ac3b2ed8f0db195af3` `lean/Yulang/I143AxisFamily680.lean`
- `1d6803f3dca84a9d2aebf71927039e5a3ef6333f` `lean/Yulang/I143AxisResume680.lean`
- `9d55fcb6df7a81fec2997971ac2f9dc3a2e648da` `lean/Yulang/I143CapturedUpper680.lean`
- `462d6bc9352caadc1a13f8c77654ec13895c0c7f` `lean/Yulang/I143CheckedContradiction680.lean`
- `e28b116394d82e67fe46ccb39af8bf60439e9437` `lean/Yulang/I143CompactObservation680.lean`
- `48a4485c6d51a247267254649716229da5fa178e` `lean/Yulang/I143CompareHeads680.lean`
- `3208b1bf0e7ce2110ecfa27c4a860849d174ab52` `lean/Yulang/I143DiagonalObservation680.lean`
- `973ee7f5d5f6b4416f45a5493f294cec255a5d74` `lean/Yulang/I143FreeAxisFamily680.lean`
- `673f7caea802eaeac3835d3c67f1b1465a205565` `lean/Yulang/I143FreshWitness680.lean`
- `42743da17a81415d6081abc9202afe732cc40d6b` `lean/Yulang/I143LatticeExpose680.lean`
- `6470a14512c133951187743e6899e07a3299bcb0` `lean/Yulang/I143OrderedArrowMeet680.lean`
- `84a2977081241fbd9900d209dd536a60c2056855` `lean/Yulang/I143RecheckReject680.lean`
- `7f56b334aa9c897e5dcbfac0e9e32108f64f61ba` `lean/Yulang/I143RepeatedPartial680.lean`
- `057a33835bb43dc8a245a0f7dbd7cb90bda88053` `lean/Yulang/I143RepeatedResidual680.lean`
- `676f8b00f4b0f3bd55991d6d9055d33e06a9af74` `lean/Yulang/I143ResidualStage680.lean`
- `25e0566a378127d6e18ecf757e56407539b5bb00` `lean/Yulang/I143ShapedDiagonal680.lean`
- `092635ba3eac3348aa85dc4016fb180a7670f4df` `lean/Yulang/I143SharedSandwich680.lean`
- `8ebc4863da753dc38a507c4ad88ec765e849976c` `lean/Yulang/I143SymbolicDiagonal680.lean`
- `b6eb7af74ff281e50967fea27bc9f224c4d1c729` `lean/Yulang/I143SymbolicResume680.lean`
- `f80e7d9ce1d22ebf357e3114f2f31b462cc08696` `notes/design/i143-c680-annotated-strict.txt`
- `f94a2839c1043ae8c1e334c657536efb2540ab01` `notes/design/i143-c680-axes-verified.txt`
- `ba0a465fe53a8d6d358c071313811ab96f8e6592` `notes/design/i143-c680-compact-observation-strict.txt`
- `73a4bbff2ebbadb0abb7363ef780f9c15c940e9b` `notes/design/i143-c680-contradiction-strict.txt`
- `37401a9440a179257c8fbb77fcd7db08a725f82a` `notes/design/i143-c680-deadline-counterexample.txt`
- `20737091c16132f10d01bc27cafb5dc00edec0fc` `notes/design/i143-c680-diagonal-strict.txt`
- `30e59408441481a311c12909ac07efb10f4b0733` `notes/design/i143-c680-free-axis-strict.txt`
- `ba2dc35518132b662a01287170f85bb9daf648aa` `notes/design/i143-c680-fresh-witness-strict.txt`
- `81ea1a3713fd909492996b69d77d5fc6e9273090` `notes/design/i143-c680-frozen-failure-strict.txt`
- `aed3308ad95efbf87a8666c77a6cfe6883ccaf15` `notes/design/i143-c680-frozen-worklist-strict.txt`
- `bbd8847b9bf94681b2ec7ae60e6a97e8bfd8de6b` `notes/design/i143-c680-latest-counterexample.txt`
- `380d659e745f730c040ea19136a35192b5d33b0b` `notes/design/i143-c680-lattice-strict.txt`
- `82a3790d69fce2f82fa63bfa8d9b73bc640a2cb1` `notes/design/i143-c680-old-route-strict.txt`
- `a94a21cdca68a80abd880d9be7739c3979018f28` `notes/design/i143-c680-recheck-kernel-ready.txt`
- `09d9269be7f188495d40e845d7f0e479fab0e3c8` `notes/design/i143-c680-recheck-runtime.txt`
- `370939ab2004d3875a6ff44182edc8a7f288e979` `notes/design/i143-c680-repeated-residual-strict.txt`
- `79594b1ebd29b4af713714a7a0da1902a875fcbf` `notes/design/i143-c680-repeated-strict.txt`
- `661654e8a7629abb2ee7c54f1bc4ad2aee7d556d` `notes/design/i143-c680-shared-sandwich-strict.txt`
