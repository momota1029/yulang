# 逆転が 1 か所だけの列を 1 回でマージする

[計画](plan.md)。[最初の逆転まで](../2026-12-29-sorted-prefix/README.md)の
元の順序を維持したまま、後半も非減少なら直接マージする。
後半の最初と最後の隣接対、先頭と末尾を先に調べ、残りの隣接対を 1 回ずつ調べる。
[降順の検査](../2026-12-29-descending-order/README.md)で、後半の先頭が末尾以上と
分かっているのに途中に上昇があれば、必ず下降もある。そこでは後半を再検査しない。

`mid` を後半の先頭、`i` と `j` を左右の次の位置、`k` を出力位置とする。
[Merge.lean](Merge.lean) で `i+j=mid+k` と両端の制約の初期化、出力が残る間の候補の存在、
一歩進めた後の保存、同値で左を選ぶこと、終了時に両側を使い切ることを確認した。
`--trust=0` で `start` は `propext` と `Quot.sound`、`tied` は `propext`、
`available`、`step`、`complete` は `propext`、`Classical.choice`、`Quot.sound` に依存。
隣接比較や整列全体、Rust 実装との対応は証明の範囲外。

## 候補の比較

[試作](adjacent.py)では有限性の検査を外し、
[後半を順に検査](join.txt)と[端を先に検査](guarded.txt)を試した。
65,536 件の最後の 1 件だけが小さい場合は −70.37% と −67.01%。
[両者を直接比較](paired.txt)すると中央での逆転で後者が −7.26%、
残りの 5 入力は再抽出の区間に 0 を含む。途中に 2 回目の逆転があり、最後にも逆転が
あるときに早く戻れる後者を選び、端で調べた隣接対の重複と、降順検査後の再検査を除いた。

## 公開関数

[共通手順](../2026-12-29-descending-order/runs.sh)。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、JIT 版で `jit` を追加。
入力作成後の `say 0` から `say 1` までに、有限性検査、出力の準備、必要な機械語生成と
`order` の実行を含めた。全件の表示と照合は計時外。
2 組予熱後、ABBA と BAAB 各 8 組を混ぜて計測した。組内 2 回の平均の中央値を ms で示す。
[通常版](plain.txt)と [JIT](jit.txt)に最小・最大、連続 4 組ずつ再抽出した
変化率の中央 95% を併記。元データは同名の CSV。ビルド間で実行時間帯が異なる。

| 入力 | 件数 | 通常版 | 変化 | JIT | 変化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 最後に小さい値 | 127 | 0.153 → 0.058 | −61.78% | 0.143 → 0.055 | −61.85% |
| 同上 | 8,192 | 0.406 → 0.131 | −67.79% | 0.417 → 0.124 | −70.27% |
| 同上 | 65,535 | 2.900 → 0.976 | −66.35% | 3.444 → 0.917 | −73.38% |
| 同上 | 65,536 | 3.000 → 0.973 | −67.56% | 2.610 → 0.830 | −68.21% |
| 同上 | 65,537 | 1.269 → 0.851 | −32.96% | 1.878 → 0.879 | −53.21% |
| 中央で逆転 | 65,536 | 13.690 → 1.171 | −91.45% | 3.067 → 0.896 | −70.78% |
| 最初だけ大きい値 | 65,536 | 22.621 → 0.668 | −97.05% | 3.757 → 0.937 | −75.05% |
| 前後半の入れ替え | 65,536 | 10.984 → 1.060 | −90.35% | 2.960 → 0.859 | −70.99% |
| 同値のある 2 列 | 65,536 | 11.656 → 1.345 | −88.46% | 2.650 → 0.729 | −72.51% |
| 後半で再度逆転 | 65,536 | 11.975 → 11.841 | −1.11% | 2.633 → 2.616 | −0.66% |
| 最初の逆転が早い列 | 65,536 | 26.729 → 26.936 | +0.77% | 6.913 → 6.878 | −0.51% |
| 同値多数 | 65,536 | 27.265 → 27.425 | +0.59% | 6.378 → 6.363 | −0.23% |
| 散在 | 65,536 | 28.965 → 29.029 | +0.22% | 8.272 → 8.217 | −0.66% |

先頭 9 入力は両版とも 16/16 組短縮。整列済みの区間 2 本を発見すると
最悪 O(n log n) の段階的なマージが O(n) の検査とマージで済む。
同値のある 2 列では、[JIT の前](jit-before-counters.txt)から[後](jit-after-counters.txt)
で `local` が 557,056 → 65,536、`checked` が 98,303 → 131,068。
[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)も同じ差になった。
残りの 4 入力はいずれも再抽出の区間が 0 をまたぎ、差を判別できない。
後半の端を通過した後で逆転が見つかる場合、一般のマージの前に最大 O(n) の検査が残る。

[境界入力](boundaries.py)は長さ 0〜7 の 3 値の全列と、2 のべき乗の前後、
同値、符号の異なるゼロ、分割位置と逆転位置を変えた列。92 プログラム、
4,240 列、266,124 要素の `order` と `rank` が両版で参照結果に一致。
[計時](meter.tsv)は 121 起動、98.18 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-two-runs
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" dynamic down tworuns
bash "$v/2026-12-29-column-scans/build.sh" "$w" down tworuns
source "$v/2026-12-29-descending-order/runs.sh"
compiler=dynamic
driver=$d/adjacent.py
for variant in join guarded; do
    trial_order "$variant" down before "$variant" order-late-{127,8192,65535,65536,65537} order-{split32768,front,rotation,overlap,again,initial,ties,scattered}-65536
done
trial_order paired down join guarded order-{late,split32768,again,initial,ties,scattered}-65536
public_order down tworuns order-late-{127,8192,65535,65536,65537} order-{split32768,front,rotation,overlap,again,initial,ties,scattered}-65536
```
