# C617 focused reproduction

Use official Lean 4.35.0 revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc with -j 1 --trust=0 -DwarningAsError=true.
Use baseline.json and its exact inherited manifests; put compiled baseline files in oleans, new source in new/Yulang and new/Audit.

```bash
bash compile.sh S5BatchPreparation617 Audit/Cycle617SharedPreparation S5BatchGates617 S5BatchMemo617 Audit/Cycle617BatchGates
bash run-archive.sh "$PWD"
```

Archive: copy ReplayBatch617.lean.txt to archive/ReplayBatch617.lean. Copy c616/ReplaySourceRoster616.lean.txt (Git blob 58d1c365c7ca7d3fbb21e8595643e2573d4d3eb4) to archive/C617PreviousReplay.lean; this builds and executes the unchanged individual check before the grouped batch checks. Copy c604/Archive604.lean.txt (e888e4342481c6ff188f485de32742253fca1386) and c604/Synthetic604.lean.txt (b13adc60db6e524b2af886008bcc7133281d3995) as archive/Yulang/GeneralDeclarativeI65I74SurfaceA2S5Archive604.lean and archive/Yulang/C607SyntheticInput604.lean, respectively.
The existing single-call reference fixtures are unmodified. Grouped tests use exact byte arrays from that archive, not a host runtime parser or generated external results.
Optional CountBatch617.lean.txt: copy as archive/CountBatch617.lean, and check with the same strict Lean flags and LEAN_PATH pointing to archive/out after the archive run. This counts the explicit reference plan only, without claiming real timing.
No CI, Rust, full Lake rebuild or integration adoption claimed.
