# Reproducing C613's focused verification

Use official Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
Set LEAN_BIN to its executable path if you are not using the default layout.

- The baseline is the C612 work tip in parent-and-original-input-pins.json.
  Recreate the previously pinned 4,557 focused dependency blobs using C612's manifest and its
  dependency recipe, or use a verified exact overlay for those same blobs.
  Keep that compiled dependency set in oleans/Yulang and oleans/Main.olean
  at the build root. C613 did not rebuild all baseline dependencies.
- Copy the eight pinned C612 Lean sources and all six C613 production files
  from lean/Yulang into new/Yulang without modifying bytes. The three C613
  audits go in new/Audit. Copy compile.sh.txt to compile.sh.
- From that build root, compile with bash compile.sh:
  K2Observation612 K2Cover612 OnePrepWrites612 OnePrepTickets612 OnePrepEntry612
  AuthoredRoleSites612 OnePrepAccounting612 OnePrepExamples612, in this order;
  then RoleOrder613 RoleIngress613 RoleTickets613 RoleBytes613 RoleControls613 RoleRootReceipt613;
  then Audit/Cycle613Order Audit/Cycle613Ingress Audit/Cycle613Routes.
  The script supplies -j 1 --trust=0 -DwarningAsError=true.
- Copy ReplayRoleIndex613.lean.txt to archive/ReplayRoleIndex613.lean,
  and the two pinned original archive fixtures to archive/Yulang as
  GeneralDeclarativeI65I74SurfaceA2S5Archive604.lean and C607SyntheticInput604.lean.
  Copy run-archive.sh.txt to run-archive.sh and run bash run-archive.sh "$PWD".
  This verifies the actual authored byte fixtures, additional controls,
  and a static check of Lean definition references. Exact timings are host-dependent.

C613's accepted evidence is the focused build, three axiom audits, same-byte
separate replay, and terminal readable logs, not a full repository CI or a
Rust performance claim.
