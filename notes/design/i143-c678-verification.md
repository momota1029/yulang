# C678 verification manifest

Pinned integration `55e4be90f503d85dcbeb4ba6507d0b8c9c73b2f1`; 211 matching focused baseline source blobs. Frozen C677 input and soundness blobs `49a91212e6918ea5838889d31d14e542cee80506`, `3803ee3b3731c65bced4f6027b51526eddeb56f4`. Official Lean 4.35.0 build `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Focused Lake 228 jobs.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake --no-ansi build --wfail \
  +Yulang.I143ResolvedCoreResume678:olean \
  +Yulang.I143PairVariance678:olean \
  +Yulang.I143ClauseRecovery678:olean \
  +Yulang.I143MixedPairShape678:olean \
  +Yulang.I143ScopedLower678:olean \
  +Yulang.I143MixedFactor678:olean \
  +Yulang.I143ScopedResumeTrial678:olean \
  +Yulang.I143NoRigidRecovery678:olean \
  +Yulang.I143DirectRecovery678:olean \
  +Yulang.I143PairTreeExtrema678:olean \
  +Yulang.I143FamilyTransport678:olean \
  +Yulang.I143PairTreeMatcher678:olean
```

Strict audit command for each driver: `lake env lean -j 1 --trust=0 -DwarningAsError=true <driver>`. `I143C678BothCoverage` imports the original C678 audit driver: compile `Audit/I143C678.lean` to `Audit/I143C678.olean` under an isolated LEAN_PATH before running it. All new input modules were separately rebuilt from fetched Git bytes with those strict options. This is focused verification, not a clean whole-library build or hosted CI result.

Drivers (12):

- `Audit/I143C678.lean`
- `Audit/I143C678BothCoverage.lean`
- `Audit/I143C678EchoCoverage.lean`
- `Audit/I143C678FamilyTransport.lean`
- `Audit/I143C678KernelReplay.lean`
- `Audit/I143C678Mirror.lean`
- `Audit/I143C678MixedShape.lean`
- `Audit/I143C678OneCoverage.lean`
- `Audit/I143C678PairTree.lean`
- `Audit/I143C678PairTreeMatcher.lean`
- `Audit/I143C678Recovery.lean`
- `Audit/I143C678ScopedTrial.lean`

## Independent readback source blobs

### first fixed candidate

Commit `de67909c025270e977f45d012314597735a23b4f`.

- `lean/Yulang/I143ResolvedCoreResume678.lean` — `ac2b3836cf4190e5fc4fe61af602e4f5654aa330`
- `lean/Yulang/I143PairVariance678.lean` — `d26101143b75749b31cb1d93b4f705f5e8728224`
- `lean/Yulang/I143ClauseRecovery678.lean` — `efd51d424c345f07d286ad8f6f7c8c7fb68a7f83`
- `lean/Audit/I143C678.lean` — `51d940672aee688d0062494654165f655952e1f1`

### exact mixed value/effect shape

Commit `6e02a97c6348f5d24589b740ed38dfde6cc38ba3`.

- `lean/Yulang/I143MixedPairShape678.lean` — `59a47148a4a5d0cee61981dbc5757ac642c7ef81`
- `lean/Audit/I143C678MixedShape.lean` — `e8fa75d537a95351c539e9d4386136964d8621f1`

### separate scoped trial / empty-worklist recovery

Commit `5a418342b5c99d4cb754d85f62de99fd43025839`.

- `lean/Yulang/I143ScopedLower678.lean` — `e79ffba51ad67c54b949a6337f1f4b312b34793d`
- `lean/Yulang/I143MixedFactor678.lean` — `31d3ce53a084c6cd302494a2d16c616a6dec196c`
- `lean/Yulang/I143ScopedResumeTrial678.lean` — `71e93b7a154841fd61b3037655bf2a56768a8f59`
- `lean/Yulang/I143NoRigidRecovery678.lean` — `87cfad55686c7b27c19434caf2ad8b1df13957cb`
- `lean/Audit/I143C678ScopedTrial.lean` — `a4ee311dea04265cebab5173bf1b7c87b2b9cdbe`
- `lean/Audit/I143C678Recovery.lean` — `434d9468e099c32e71a2dbe072aac45ec1030e65`

### kernel replay and mirror obstruction

Commit `dafafbab02427eb3121761d9941bd7cdaf56f388`.

- `lean/Audit/I143C678KernelReplay.lean` — `0d9d93494be1e584cb372a8f401ad623022e4811`
- `lean/Audit/I143C678Mirror.lean` — `ccdbef33151cc05f5237eb12eb0d3f0f313432a1`
- `lean/Audit/I143C678EchoCoverage.lean` — `9a13f2cdadc1628320c2862d2c3cee8b2d17d825`

### both and algebraic pair trees

Commit `dc390ec898165302a9e7ddbfb77aa7288161cbb3`.

- `lean/Yulang/I143DirectRecovery678.lean` — `fdfacb499a08c119c124b9036be26c3ba0ae7c40`
- `lean/Yulang/I143PairTreeExtrema678.lean` — `efa33d9d5fd79959e648bfc3e2350e877d11c74a`
- `lean/Audit/I143C678BothCoverage.lean` — `afe18955618d4d5d6b297c70419f98bd768fb283`
- `lean/Audit/I143C678PairTree.lean` — `91aa353264d1e8a5b49a59f81ef46dc80a06c0fc`

### generic family transport

Commit `bd3605f8aa3198821817fee27edd723a6ff22462`.

- `lean/Yulang/I143FamilyTransport678.lean` — `6437c74028ce49cd9acf8f05971787b05cd36fb9`
- `lean/Audit/I143C678FamilyTransport.lean` — `f0075b10739e72acb63e1a7355b9e1450944424a`

### scoped tree matcher and actual pure readback

Commit `1bcc689b0ca0fc3bd5c2daa1df9a83c9e32c36cb`.

- `lean/Yulang/I143PairTreeMatcher678.lean` — `64b7b9df8f9d4243cb2780cf9a8116c942c1a832`
- `lean/Audit/I143C678PairTreeMatcher.lean` — `81ea57d8bb2e98491df2faf72836dffa264556de`
- `lean/Audit/I143C678OneCoverage.lean` — `b6c95b81dbb6a29368110f2d663f999817604094`

### Late isolated mirror prototype

Strict standalone driver: `Audit/I143C678MirrorNext.lean`. It imports the previously replayed checked matcher and solver; it is deliberately not part of the frozen entry or full aggregate. See `i143-c678-mirror-next-audit.txt`.
