# 応答できる腕を確認してから可視性を調べる

即時応答が不可能な形なら、通常の値へ戻る前の探索を省く。
即時応答を実行するときは候補の可視性を必ず確認する。
[外側の作用](../2026-12-29-scalar-transfer/README.md)の `outer-10` では
即時応答 2,047 回のまま、外側の探索が 2,046 → 1,023 回、内側が 2,047 回。
これらは探索の呼び出し箇所に一時的な記録を追加して数えた。

`outer-12` は JIT で 31.421 → 27.186（15/16 組で短縮）、通常版で 62.188 → 53.235
（16/16）。同条件の動的命令数は 187,065,938 → 155,836,100。
`outer-10` も 40,367,521 → 34,268,410 となる。
短い場合には積み重なる探索も少なく、同じ比率の短縮は見込めない。

## 検査範囲と再現

[計画](plan.md)と[実装の組み合わせ](versions.sh)を参照。
[GuardedLookup.lean](GuardedLookup.lean) の補題は記載した列や遷移を前提とする。
Rust による形の判定と実行全体の対応は証明の対象外。
`--trust=0`、警告をエラーとする検査と `#print axioms` の結果の和集合は `propext`、`Classical.choice`、`Quot.sound`。
[動的命令数](ir.tsv)は Callgrind の命令参照。前後で [JIT](jit-before-counters.txt) と [通常版](plain-before-counters.txt) の出力と経路の記録を照合し一致。
準備済みの処理の記録は [JIT](jit.txt) と [通常版](plain.txt) に分けた。時間の単位は ms。
[対照の JIT](jit-pairs.txt)、[対照の通常版](plain-pairs.txt) は元のプログラムを含む測定。
対にした各 16 組の中央値を示し、個々の測定を CSV に残した。
[起動と計時](meter.tsv) は 116 起動相当、合計約 293 秒。共有機上の計測で段階間の絶対時間には時間帯の差も入る。
リポジトリ直下から実行する。`EXAMPLES` は元の比較用プログラムのディレクトリ。

```bash
v=notes/verification
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$v/2026-12-29-guarded-lookup/GuardedLookup.lean")
export EXAMPLES
bash "$v/2026-12-29-scalar-transfer/replay.sh" 2026-12-29-guarded-lookup
```
