# 候補までに閉じた保護を判定する

[前段](../2026-12-29-guarded-lookup/README.md)で残った可視性の検査に対して、
最初の候補の手前だけを調べる。保護を高々 16 件の局所配列に記録し、
活性化で範囲内の末尾を外す。未解決の保護がなければ最初の候補を返せる。
個数が上限を超えた場合や、保護の解除を確認できない場合は既存の探索を使う。
候補より手前だけで完了する場合の木の確保を省ける。

短い列 117,649 通りで検査した。`outer-10` の試行では即時応答 2,047 回のまま、
一時的な記録で数えた従来の探索が外側 1,023 → 0、内側 2,047 → 0。
`outer-12` の命令参照は 155,836,100 → 130,012,892。
JIT で 26.976 → 23.032（16/16 組で短縮）、通常版で 24.094 → 20.950（14/16）。
`fork-10` の命令参照は前後とも約 687 万で、短縮の見られた形は限られる。

## 検査範囲と再現

[計画](plan.md)と[実装の組み合わせ](versions.sh)を参照。
[VisibleGuards.lean](VisibleGuards.lean) の補題は記載した列や遷移を前提とする。
Rust による形の判定と実行全体の対応は証明の対象外。
`--trust=0`、警告をエラーとする検査と `#print axioms` の結果の和集合は `propext`。
[動的命令数](ir.tsv)は Callgrind の命令参照。前後で [JIT](jit-before-counters.txt) と [通常版](plain-before-counters.txt) の出力と経路の記録を照合し一致。
準備済みの処理の記録は [JIT](jit.txt) と [通常版](plain.txt) に分けた。時間の単位は ms。
[対照の JIT](jit-pairs.txt)、[対照の通常版](plain-pairs.txt) は元のプログラムを含む測定。
対にした各 16 組の中央値を示し、個々の測定を CSV に残した。
[起動と計時](meter.tsv) は 116 起動相当、合計約 243 秒。共有機上の計測で段階間の絶対時間には時間帯の差も入る。
リポジトリ直下から実行する。`EXAMPLES` は元の比較用プログラムのディレクトリ。

```bash
v=notes/verification
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$v/2026-12-29-visible-guards/VisibleGuards.lean")
export EXAMPLES
bash "$v/2026-12-29-scalar-transfer/replay.sh" 2026-12-29-visible-guards
```
