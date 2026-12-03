# C616 focused reproduction

Toolchain: official Lean 4.35.0, eb6cafb7290e8bd5f2937522d8d804f58f02bafc. Pin the baseline files from baseline.json and existing C612 and C615 manifests. Build focused modules with `-j 1 --trust=0 -DwarningAsError=true`.
Put exact Git source in new/Yulang and new/Audit, and exact compiled baseline in oleans. From the reproducible working root containing compile.sh run:

```bash
bash compile.sh S4SourceRoster616 Audit/Cycle616SourceRoster S5RosterPreparation616 S5RosterBytes616 Audit/Cycle616RosterGates
bash run-archive.sh "$PWD"
```

Archive layout: copy ReplaySourceRoster616.lean.txt to archive/ReplaySourceRoster616.lean. Copy the fixed C604 Archive604.lean.txt (e888e4342481c6ff188f485de32742253fca1386) and Synthetic604.lean.txt (b13adc60db6e524b2af886008bcc7133281d3995) to archive/Yulang/GeneralDeclarativeI65I74SurfaceA2S5Archive604.lean and archive/Yulang/C607SyntheticInput604.lean, respectively.
For DualK2Smoke.lean.txt run Lean on the identical source as a .lean file with LEAN_PATH pointing to oleans and the same strict flags. This supplements the 240-input archive with two original, same-field, separately owned Label calls that both stop at K2; the Keep calls in the archive both accept and reject swapped reports.
Full Lake/Rust/integration CI untested.
