# 数値レジスタからそのまま即時応答へ進む

数値レジスタから扱える応答では、送信の度に通常の値に戻す処理を省く。
一回で応答し終えることを確認できない経路には通常の継続を用いる。
読み出し、書き込み、最後の読み出しの順を保ち、途中までの更新を再実行しない。

10 万段の `state` は準備後の JIT で 34.109 → 26.330、通常版で 35.863 → 28.874。
4,096 段の命令参照は 11,307,604 → 9,353,817。時計を含む JIT は 33.638 → 24.903。
一方で外側の作用が入る `outer-10` は JIT で 3.555 → 4.255、通常版も 16.89% 増。
応答できない場合にも腕を探す前の可視性判定が重複する。ここは
[次の調査](../2026-12-29-guarded-lookup/plan.md)で切り分ける。
[初期状態](state-before.txt)で継続の保存が既に 0 の例にも改善がある。

## 検査範囲と再現

[計画](plan.md)と[実装の組み合わせ](versions.sh)を参照。
[Immediate.lean](Immediate.lean) の補題は記載した列や遷移を前提とする。
Rust による形の判定と実行全体の対応は証明の対象外。
`--trust=0`、警告をエラーとする検査と `#print axioms` の結果の和集合は `propext`、`Quot.sound`。
[動的命令数](ir.tsv)は Callgrind の命令参照。前後で [JIT](jit-before-counters.txt) と [通常版](plain-before-counters.txt) の出力と経路の記録を照合し一致。
準備済みの処理の記録は [JIT](jit.txt) と [通常版](plain.txt) に分けた。時間の単位は ms。
[対照の JIT](jit-pairs.txt)、[対照の通常版](plain-pairs.txt) は元のプログラムを含む測定。
対にした各 16 組の中央値を示し、個々の測定を CSV に残した。
時計を挿入した単独プロセスの結果は [JIT](jit-cli.txt) と [通常版](plain-cli.txt) に分けた。
[起動と計時](meter.tsv) は 152 起動相当、合計約 203 秒。共有機上の計測で段階間の絶対時間には時間帯の差も入る。
リポジトリ直下から実行する。`EXAMPLES` は元の比較用プログラムのディレクトリ。
最初の試行で照合用の例に誤りがあり、修正前の失敗 1 回を台帳に含めた。
```bash
v=notes/verification
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$v/2026-12-29-scalar-transfer/Immediate.lean")
export EXAMPLES
bash "$v/2026-12-29-scalar-transfer/replay.sh" 2026-12-29-scalar-transfer
```
