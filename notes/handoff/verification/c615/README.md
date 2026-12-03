# C615 focused replay

- Lean 4.35.0, revision eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Compile the preserved sources with `-j 1 --trust=0 -DwarningAsError=true`. Build or reuse the exact dependencies in baseline-additions.json and its C612 manifest.
- Execute `compile.sh S2Ranked615 Audit/Cycle615S2Rank S5RankShare615 Audit/Cycle615RankWalk S5RankedPrepare615 S5RankedBytes615 Audit/Cycle615FusedRank S5RankedControls615 Audit/Cycle615RankedControls` from a focused replay root.
- The replay root uses new/Yulang and new/Audit for these source files; oleans holds the exact baseline. compile.sh expects the same official toolchain path relative to that root.
- For the archive, place the published ReplayRanked615.lean.txt in archive/ReplayRanked615.lean. Place the existing c604/Archive604.lean.txt (e888e4342481c6ff188f485de32742253fca1386) in archive/Yulang/GeneralDeclarativeI65I74SurfaceA2S5Archive604.lean and c604/Synthetic604.lean.txt (b13adc60db6e524b2af886008bcc7133281d3995) in archive/Yulang/C607SyntheticInput604.lean. Run `bash run-archive.sh "$PWD"`.
- All commands are focused; no aggregate Lake build, Rust compilation, or integration adoption is claimed.
