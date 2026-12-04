# Focused reproduction for C622 / I-119

- Official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), `-j 1 --trust=0 -DwarningAsError=true`.
- [Positive bytes](positive.yu); raw Git blob `ec876624ab7415843f9b2ede2256589028707d32`, SHA-256 `e8f85f2d0d674d17d9435dec654b4e9377e2ec1bcf436f84ba777f0e2842c2a1`, 883 bytes; includes the multibyte character `左`.
- Compile new modules in dependency order after building unchanged C620 dependencies: Source622 → Replay622 → Goal622 → FixtureData622 → Independent622. Ground622 imports Replay; Ingress622 imports Goal. Run the dedicated audit with the same strict flags. The frozen universal proposition is stated but not claimed proved.
- The runtime comparison imports FixtureData622; evaluate `checkOriginal positiveBytes 15 exClaim exWire`, and compare single-field mutants for the completion bit, foreign issuer, phase-zero grant, write address, prewrite/after read, forged nonedge/empty K2 path, lower-only and upper-only alias tags. Runtime `#eval` is distinct from a kernel-checked proposition.
- The old C620 modules and integration branch are unchanged. No full `lake build`, `verify-lean.sh`, or Rust parser claim.
