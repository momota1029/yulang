# 同順位を元の位置に戻す 2 回の走査

[計画](plan.md)。[標準ライブラリ](../../../lib/std/stats/order.yu)の `twice_ranks` は
符号付き順位検定でも利用する。0 始まりの整列後の区間 [a,b] なら答えは整数
`2+a+b`。`rank` だけが最後に 0.5 倍する。

1. 安定な添字列を順に読み、各要素の元の位置に区間の開始位置を置く。
2. 逆にたどり、同じ位置を読み出して終了位置と 2 を加える。開始位置を消費したら
   一つ前の区間の末尾へ移る。各位置に各走査で 1 回だけ書く。
3. 先頭と末尾が同じ有限値なら全要素が同順位になる。空でないときだけ両端を調べ、
   同じなら全要素に n+1 を置ける。正負のゼロは等しい。

[Ranks.lean](Ranks.lean) の `assigned`、`doubled` は、出力先の単射性と走査の重複なしを
仮定した読み書きと合計、`boundary` は前の区間に移る際の等式を扱う。
整列全体の正しさ、区間の発見、Rust の実行は対象外。
`lean/` から `lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-tied-ranks/Ranks.lean`。
使用公理は `propext`、`Quot.sound`、最後の補題では `Classical.choice` も使う。

## 試作で生じた悪化

[昇順検査](../2026-12-29-ascending-order/README.md)の直後に固定して、
`rank` の変更だけを比較した。同じホスト、JIT 有効、入力準備後の 16 組。
各行の前後だけを比較し、別の回の絶対値は比較しない。

- [2 回の走査](ranks.txt)は同値の多い 65,536 件で 28.438 → 12.347 ms。
  全同値では従来の内側ループも 1 回で済み、2.914 → 3.989 ms に悪化した。
- [両端が同じなら定数を返す写像](tied.txt)でも全同値は 2.772 → 3.806 ms だった。
- [一定の値の書き込みだけの実験](fills.py)では 65,536 件の繰り返しが 3.621 ms、
  順番に代入すると 0.440 ms。[実数に直す処理を含む例](fills.txt)は 4.134 → 0.769 ms。
- そこで全同値には[順番に代入する版](solid.txt)を使い、4.478 → 1.074 ms に短縮した。
  後の[定数列の高速化](../2026-12-29-range-fill/README.md)で写像の方が速くなったので、
  最終版は全同値に写像を使う。次表は代入版の再測定。

| 順位の入力 | 件数 | 前 ms | 後 ms | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 同値が多い | 65,536 | 27.950 | 11.942 | −57.27% | 16/16 |
| 広い分布 | 65,536 | 46.301 | 14.311 | −69.09% | 16/16 |
| 昇順 | 65,536 | 20.252 | 4.101 | −79.75% | 16/16 |
| 降順 | 65,536 | 38.259 | 8.875 | −76.80% | 16/16 |
| 全同値 | 65,536 | 3.016 | 0.916 | −69.63% | 16/16 |
| 同値が多い | 8,192 | 5.785 | 3.933 | −32.02% | 16/16 |
| 同値が多い | 127 | 0.613 | 0.624 | +1.80% | 5/16 |

127 件は[再抽出の区間](repeat.txt)が 0 をまたぐ。小さい入力での短縮は不明。
[計時記録](meter.tsv)は計 73 起動、132.17 秒。
標本は [2 走査](ranks.csv)、[写像](tied.csv)、[一定値](fills.csv)、
[代入](solid.csv)、[再測定](repeat.csv)。
別実行の経路は [元](ascending-all.txt)、[2 走査](ranks-all.txt)、
[写像](tied-all.txt)、[代入](solid-all.txt)。
[版の復元](versions.sh)と[試作の復元](prototypes.py)を使う。

```bash
set -euo pipefail
v=$PWD/notes/verification
d=$v/2026-12-29-tied-ranks
a=$v/2026-12-29-ascending-order
s=$v/2026-12-29-stable-order
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
python3 -B "$d/prototypes.py" "$w"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" ascending ranks tied solid
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(rank-{ties,scattered,sorted,down,same}-65536 rank-ties-8192 rank-ties-127)
mkdir "$w/tasks"
python3 -B "$a/measure.py" --inputs "$w/tasks" "${args[@]}"
for t in ascending ranks tied solid; do
    bash "$s/counters.sh" "$w/$t-counter" "$w/$t-jit" "$w/tasks/"*.yu
done
for t in ranks tied solid; do
    taskset -c 6-8 nice -n9 python3 -B "$a/measure.py" 16 "$w/ascending-jit" "$w/$t-jit" "${args[@]}" > "$w/$t.csv"
    python3 -B "$a/measure.py" 16 "$w/$t.csv"
done
taskset -c 6-8 nice -n9 python3 -B "$d/fills.py" "$w/ascending-jit" > "$w/fills.csv"
python3 -B "$d/fills.py" "$w/fills.csv"
```
