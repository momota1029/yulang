# 同値の要素を入れ替えずに降順を処理する

[計画](plan.md)。有限性の検査と、[最初の逆転](../2026-12-29-sorted-prefix/README.md)
を探す処理は共通。最初の逆転より前に上昇があれば降順でない。
この先頭部分は既に非減少と分かっているので、両端が等しいことを検査する。
次に、逆転直後の値が末尾以上、最後の隣接対が非増加であることを確かめてから、
その間の上昇と同値の有無を調べる。

- 厳密な降順では元の添字を逆に列挙する。
- 同値を含む降順では、同じ値の連続区間 `[lo, hi)` が移る位置
  `[n−hi, n−lo)` に先頭の `lo` を置く。次の走査でその位置から
  `lo, lo+1, …, hi−1` と元の順に列挙する。
- 上昇が見つかれば一般のマージに戻る。末尾近くで見つかると事前走査の時間が余分にかかる。

[Descending.lean](Descending.lean) は添字の反転、厳密な順序の向き、
同値の区間の位置と元の添字の増加を扱う。`--trust=0` で `reversed` と `stable` は
`propext`、`Quot.sound`、`strict` と `group` は加えて `Classical.choice` に依存。
有限値検査の実装、比較とループを含む公開関数全体の証明は含まない。

## 判定の選択

[試作](direction.py)は関数を抜き出し、有限性の検査を計時から外した。
[厳密な降順だけ](strict.txt)では、7 件ごとに値の変わる列に効果がなかった。
[常に同値の区間を復元](groups.txt)する場合、厳密な降順で −69.24%。
[二つを分ける](both.txt)と厳密な降順で −81.61%、同値を含む降順で −74.51% だった一方、
最後の 1 件が上昇する列は +8.86%。[両側から検査](sides.txt)すると最後の上昇を早く見つけられるが、
厳密な降順は −49.72% にとどまった。[末尾を先に見る](gated.txt)と −81.21%、
最後の上昇は −1.24% で判別できない。これを採用し、既に他の条件から従う
「末尾が先頭より小さい」の検査を取り除いた。

## 公開関数

[共通手順](runs.sh)では入力を作り、`say 0` から `say 1` の間に有限性の検査、
出力の準備、必要な機械語生成と `order` の実行を含めた。全要素の表示と照合は外。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`、JIT 版は `jit` も有効。
2 組予熱し、ABBA と BAAB 各 8 組を混ぜて比較。組内 2 回の平均の中央値を ms で示す。
[通常版](plain.txt)・[JIT](jit.txt)の範囲と連続 4 組単位で再抽出した変化率の中央 95% を併記した。
元データは同名の CSV。

| 入力 | 件数 | 通常版 | 変化 | JIT | 変化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 厳密な降順 | 127 | 0.476 → 0.047 | −90.08% | 0.450 → 0.043 | −90.41% |
| 同上 | 8,192 | 2.524 → 0.073 | −97.11% | 2.108 → 0.067 | −96.81% |
| 同上 | 65,536 | 24.342 → 0.282 | −98.84% | 4.114 → 0.842 | −79.53% |
| 同上 | 131,072 | 46.850 → 0.519 | −98.89% | 7.910 → 1.142 | −85.56% |
| 同値を含む降順 | 65,536 | 21.836 → 3.096 | −85.82% | 4.077 → 1.224 | −69.99% |
| 最後だけ上昇 | 65,536 | 21.177 → 21.159 | −0.08% | 3.950 → 3.885 | −1.64% |
| 最後から 8 件目で上昇 | 65,536 | 21.707 → 21.679 | −0.13% | 4.402 → 4.966 | +12.81% |

降順の各行は両版で 16/16 組短縮。O(n log n) のマージが O(n) の走査に変わった。
通常版と JIT 版は実行時間帯が異なり、絶対時間の比較には使わない。
最後から 8 件目で上昇すると JIT で短縮したのは 1/16 組。再抽出の区間は +8.92% から +20.57%。
[JIT の前](jit-before-counters.txt)と[後](jit-after-counters.txt)を比べると、
`checked` が 65,526 増えたまま一般のマージにも入る。
JIT の `initial` は +3.66%、`ties` は +0.87%、`scattered` は +2.74% で、
小幅な悪化も残る。[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)も記録した。

[境界入力](../2026-12-29-two-runs/boundaries.py)の全 4,240 列、266,124 要素で
両ビルドの `order` と `rank` を Python の安定整列と平均順位に照合し、一致した。
[計時](meter.tsv)は 133 起動、124.73 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-descending-order
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" dynamic shared down
bash "$v/2026-12-29-column-scans/build.sh" "$w" shared down
source "$d/runs.sh"
compiler=dynamic
driver=$d/direction.py
for variant in strict both groups; do
    trial_order "$variant" limit before "$variant" order-down-{127,8192,65536,131072} order-{blocks,rise,initial,ties,late}-65536
done
for variant in gated sides; do
    trial_order "$variant" limit before "$variant" order-{down,blocks,rise,inner,initial,ties}-65536
done
public_order shared down order-down-{127,8192,65536,131072} order-{blocks,rise,inner,initial,ties,late,scattered,sorted}-65536
```
