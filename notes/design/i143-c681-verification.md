# I-143 C681: focused verification record

- Run start: `2026-12-07T14:28:29.981Z`. Prior verified work head `d20625dbadad76d9723eabd7bd4b5b49c59e96b1` (C680 completed).
- Current integration `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`. Standing blob `0f40b5deed9f1b398384c57bfd667ec4ca21bdbb`, inbox blob `60f0ce5dea7a0040eab89713a45510101e0c282c`; unchanged at final preflight. C677 actual input and declarative semantics, C678 fixed entry and statement, and C680 proofs/entry were preserved.
- Lean 4.35.0 official release, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Local reused integration source closure: 211 Git blobs, no mismatch. The retained previous verified dependency layer was used, not recompiled wholesale.
- Independent replay after GitHub readback ran `lake env lean -j 1 --trust=0 -DwarningAsError=true -o <fresh object> <module>.lean` on 27 new modules and the same strict options without `-o` on 13 audit files. 148 distinct axiom prints had only `propext`, `Classical.choice`, or `Quot.sound`; 7 bounded replay groups passed. A focused import root using all 27 new modules also passed. [Replay output](i143-c681-replay.txt).
- No `sorry`, `admit`, new axiom, or `native_decide`. The new runtime matrix rechecked five actual positives, the rigid contradiction and malformed declaration-key collision. Runtime guards are not kernel proof of an outcome; the two new actual certificate booleans and the deeper no-alternative assertion are independently kernel-checked; exact readback theorems derive all declarative results on the two new positive ASTs. Build diagnostics from failed scratch attempts are not included in published proof files.
- Full Lake build, whole `verify-lean.sh`, hosted CI and Rust were not run. The aggregate tails are append-only imports and README; the whole aggregate is not asserted to build by this record. Branch updates were non-force with expected heads, only to `work/dots-main`.

## Publication batches

- `c48ab387ca6f979b7621c40f7f77b6f265d73216`: finite correlated interval witnesses and limits.
- `a10deef4c316e763080550df8715e96ffbeba731`: rectangle cover, exact context elimination, and rank-specific diagonal lower bound.
- `28c6c0cf8c981f1864d61c0a6ecc9b7a003a8800`: finite-rank packets and the low-rank/depth boundary.
- `5a68e4b28c066764f3ee5b6de0906133d276e320`: variant permutation and bounded tag-slot normalization.
- `d1b7278e55962091a9262a52a8837080d4ac30dc`: uniform support and bounded-slot tests for a closed recursive block.
- `570ab0c1a0b743eeb2c7d20599e7f9658129f72c`: unbounded tag-bundle basis and fresh test for a supplied candidate.
- `bb8d700a8c9e1cef0a2e424a56bc1b7bd7b93ca1`: finite support for all existing concrete syntax and legacy blocks.
- `10b9db373609fa47b4c21843cbe7512b41f80784`: checked exact envelope for the C680 compact actual counterexample.
- `888f730aec8b45f073ff4f943bd562a63d855df8`: fully shared actual AST and exact shape theorem for all three binder identities.
- `0a7b4b45ff0ce8404f05e0973cbd3d2bede3ca95`: fresh deeper actual counterexample to the new trial.
- `98abd7e61c82d52024431f41b30de255366b0e8c`: prior AST outcome regression matrix.
- `88d1f518e6d5ee5d782a50aeb35c50c60de10e16`: precise result-demand view for the next level.

All 57 verified source/log entries were read back byte-for-byte from the corresponding GitHub batches; the appended aggregates and report are part of the terminal commit. Design-only and heartbeat commits are not included in the source/log digest below.

## Source and log blobs

- `7f0e3ad35a26f1058590caa9737cbc8610edcc80` `lean/Audit/I143C681AdaptiveTags.lean`
- `b068974bf45a12ff7f993b1713542d14f8cec7f9` `lean/Audit/I143C681AllTypeSupport.lean`
- `0aa4965b4ae692418d52a3605995d859e9943476` `lean/Audit/I143C681AxisEnvelope.lean`
- `b15f1b94789d1d323aa5d91b32bc4ae10d4dee21` `lean/Audit/I143C681CandidateCheck.lean`
- `5062e9ca61faec27a66d6a0cd644b8543e05e2f5` `lean/Audit/I143C681DeeperBoundary.lean`
- `4264c066868d48376527f7e0ea1cd03447fd9ef4` `lean/Audit/I143C681EntryRegression.lean`
- `317dd83359672e002a7983d816c6fa31ebe0a7d0` `lean/Audit/I143C681EnvelopeResume.lean`
- `add5da3f39ccb748c12e605e71b7b014bf57f545` `lean/Audit/I143C681FullyShared.lean`
- `af020d700551bd8646c5aa1d894407520054e003` `lean/Audit/I143C681IntervalWitness.lean`
- `8137e0af3910d528a5afc952831c2cbf0d13a2c5` `lean/Audit/I143C681Projection.lean`
- `f2cde797213988693359284f51a433dbde93c093` `lean/Audit/I143C681RankBoundary.lean`
- `0c0a2481993f274f4a4a49b93083d13b6d6fd95d` `lean/Audit/I143C681ResultView.lean`
- `8f66ca79f36d6c82ae00b84ca93294e71824c52e` `lean/Audit/I143C681UniformBundles.lean`
- `e426baf79234e81e1454957b1100fc9797a11c3b` `lean/Yulang/I143AdaptiveTags681.lean`
- `2e9b78703140d0503fcf72b457840edd2057cf19` `lean/Yulang/I143AllTypeSupport681.lean`
- `b70b1b017aa571855e2809259df3c54759f79c6c` `lean/Yulang/I143ArgumentProjection681.lean`
- `62cc738201c413164650b2192282e064ba95ff57` `lean/Yulang/I143AxisEnvelope681.lean`
- `98e93104900d1e5549525bd09dafc484dd22b4b9` `lean/Yulang/I143CandidateCheck681.lean`
- `5ee6e9bfa43a62612de84537af7ed64d9d62f901` `lean/Yulang/I143ConcreteEnvelope681.lean`
- `af71774c4e9c16e6a1402b8da8fb156819eac1d7` `lean/Yulang/I143EnvelopeResume681.lean`
- `53606f57fc67ae67aac39edaa1821650e17369eb` `lean/Yulang/I143EnvelopeRewrite681.lean`
- `c0694c334b2c535bb926e28b349555c5e10e1090` `lean/Yulang/I143FiniteBundleBasis681.lean`
- `9e907c1ea01950176d08c1ac6e12112061976d8f` `lean/Yulang/I143FiniteDiagonal681.lean`
- `6a458074db6115e092169574e30b573b33a93c74` `lean/Yulang/I143FreshBit681.lean`
- `7791e0598d24924f578067b32e74ff80b707cc35` `lean/Yulang/I143FreshUniversal681.lean`
- `c2b2e454f81cfb58b76400966a82a371678369bb` `lean/Yulang/I143FullySharedEnvelope681.lean`
- `3a4cd2d52d2d5598f6ca118508a01ba7ee9a9a00` `lean/Yulang/I143FullySharedResume681.lean`
- `aa242310e06bdd3a1753d2e50643ddfc4211cba0` `lean/Yulang/I143FullySharedRewrite681.lean`
- `2499b390458a29946b030f2054bb431772ea542d` `lean/Yulang/I143IntervalWitness681.lean`
- `f26e575d4be1594d9cfb3f48b108d5ad8221d487` `lean/Yulang/I143RankBoundary681.lean`
- `691c26921caffd1c9492ed866df449ad20b2b1a3` `lean/Yulang/I143RankPackets681.lean`
- `a63b571b685d056ae7a0e276dd2aa32b7cd7de8a` `lean/Yulang/I143Rectangles681.lean`
- `c16882d713d42efca2f53658f822a13058e91d34` `lean/Yulang/I143ReferenceSupport681.lean`
- `05501d1e3b83a270d642b9d91f0363e12220d969` `lean/Yulang/I143ResultView681.lean`
- `219ce2aa066ccf2d0bd5dd8e72943f341f2e3966` `lean/Yulang/I143StableTagSupport681.lean`
- `55ddab9b48494d1fe4e6d4e78c760c62a1bba482` `lean/Yulang/I143TagBundles681.lean`
- `f244c0c8e12e51e37772013115d4b3ffd176f7b2` `lean/Yulang/I143TagEquivariance681.lean`
- `c3f717c0a99d36bdd8dbfd0bc804790c44a0372b` `lean/Yulang/I143TagSlots681.lean`
- `3e5f7a4410318b05570bb462a844f5a0abaaa0fc` `lean/Yulang/I143UnboundedBundles681.lean`
- `cb060651db018d8998a7ab6b916f60ffbcf4c034` `lean/Yulang/I143UniformBundles681.lean`
- `f3a3ebd3fe01ee21eaa9bde943412145b2a01fb2` `notes/design/i143-c681-adaptive-tags-strict.txt`
- `31dd65ad76f64119e6ff497bc79c99a646784e5e` `notes/design/i143-c681-all-type-support-strict.txt`
- `2209c90d5109cb7db0b31ce5be98136b1ef5e0a1` `notes/design/i143-c681-axis-envelope-strict.txt`
- `65321c36c0a7a79187814656c312da2740e3919e` `notes/design/i143-c681-candidate-check-strict.txt`
- `2887a28de31c4883346810fa0bd9f44c8cd8698b` `notes/design/i143-c681-concrete-envelope.md`
- `d323ab1f2968fb5bf8cd30492893bfdf4cd86675` `notes/design/i143-c681-deeper-boundary-strict.txt`
- `249be464bafe345ec7a48bf6de6548136129cbd8` `notes/design/i143-c681-entry-regression-strict.txt`
- `8e576fcef3e2fea0826a4ad3c2cad1fb64c34e23` `notes/design/i143-c681-envelope-resume-strict.txt`
- `655374bfdf563f34d15fe2cceba6406bd83e7271` `notes/design/i143-c681-full-support.md`
- `784a78839a8efe72bc0e403640f07e238a8672fb` `notes/design/i143-c681-fully-shared-strict.txt`
- `8181d1d2d965fef8728874f2c8b0244dd50fae37` `notes/design/i143-c681-interval-strict.txt`
- `c6100ac9a33e2a010d4d438a5a8e479d52c75253` `notes/design/i143-c681-projection-strict.txt`
- `b0e89f99cb800b36a09d10911abe198dbc897839` `notes/design/i143-c681-rank-boundary-strict.txt`
- `6342e5f7f368d7ee642c37e73ef90fdb8bde63e2` `notes/design/i143-c681-result-view-strict.txt`
- `da2fe19b79d9620795b8d116beec5b8c2f0abbc6` `notes/design/i143-c681-tag-equivariance.md`
- `bf6e296080729ce9e085e23766f486ce4b533930` `notes/design/i143-c681-uniform-bundles-strict.txt`
- `41e0b73a2c0b7e88fb177253e9e62934371d856f` `notes/design/i143-c681-uniform-support.md`
