# 昇順の統計列を元の添字で返す

[計画](plan.md)と[変更箇所](../../../lib/std/stats/order.yu)。
`order` は有限性の検査を済ませた後、隣接する逆転を最初の 1 件まで探す。
見つからなければ値が等しい部分も含めて元の順序を返す。
型を限定しない内部の `stable_order` にこの前提は置かない。
[Ascending.identity](Ascending.lean) は比較の推移性と隣接関係から、添字列の
任意の 2 点の順序を示す。実数の比較から前提を導く部分と Rust の実行は範囲外。
`lean/` から `lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-ascending-order/Ascending.lean` が通り、
使用公理は `propext` と `Quot.sound`。

## 処理系内での比較

[版の復元](versions.sh)でコンパイラを [最初の代入後の移行](../2026-12-29-initial-column/README.md)
に固定した。後続の実験で先頭部分の長さの保持と順位計算を独立に調べる。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`。
[列の生成](measure.py)を終えて `say 0` を出力してから `say 1` が書かれるまで。
結果を表示する時間とコンパイルは除き、各回の全出力を確認した。
呼び出しの中で生成する機械語の費用を含む。
予熱 2 組の後、ABBA と BAAB を各 8 組、組内 2 回の平均の中央値を ms で示す。
[標本](ascending.csv)、[範囲と組ごとの差](ascending.txt)、
[前](first-all.txt)と[後](ascending-all.txt)の別実行のカウンタ。
[集計](../2026-12-28-paths-time/summary.py)は連続した 4 組単位で
対を保ったまま 5,000 回復元抽出した変化率の中央 95% も記す。
同じホスト上の他の作業の影響がある。異なる計測回の絶対値は直接比較しない。

| 入力と処理 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 昇順の添字 | 127 | 0.537 | 0.022 | −95.86% | 16/16 |
| 昇順の添字 | 8,192 | 3.309 | 0.028 | −99.14% | 16/16 |
| 昇順の添字 | 65,536 | 7.558 | 0.357 | −95.28% | 16/16 |
| 昇順の値 | 65,536 | 7.582 | 0.453 | −94.03% | 16/16 |
| 昇順の中央値 | 65,536 | 7.443 | 0.433 | −94.18% | 16/16 |
| 同値の多い列の添字 | 65,536 | 12.245 | 12.424 | +1.46% | 8/16 |
| 広く分布する列の添字 | 65,536 | 14.796 | 15.216 | +2.84% | 6/16 |
| 降順の添字 | 65,536 | 9.353 | 9.030 | −3.46% | 6/16 |
| 末尾だけ崩れた列の添字 | 65,536 | 8.597 | 9.535 | +10.92% | 6/16 |

最後の例では走査の後に全段のマージを行う負担が残る。
[先頭の処理済み部分を飛ばす実験](../2026-12-29-sorted-prefix/README.md)で追跡した。
同値の多い列、分布の広い列、降順では復元抽出の範囲が 0 をまたぐ。

## 途中終了の判断

[探索だけを比較](probe.py)し、各 24 組で最初の逆転で終了する方法と
最後まで逆転を数える方法を調べた。
[通常版](standard.csv)の[結果](standard.txt)は昇順で 0.172 → 0.147 ms、
同値の多い列で 0.016 → 0.113 ms。
[機械語生成あり](native.csv)の[結果](native.txt)も
昇順で 0.275 → 0.245 ms、同値の多い列で 0.019 → 0.243 ms。
全走査が必要になる方法は先頭近くで乱れる列の損失が大きいため採用しなかった。
[計時記録](meter.tsv)は予備の 2 回も含め 47 起動、54.10 秒。
通常版は `columns`、機械語生成ありは `first` で探索だけを再計測した。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-ascending-order
s=$v/2026-12-29-stable-order
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-column-scans/build.sh" "$w" columns
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" first ascending
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
for name in columns-rlib first-jit; do
    taskset -c 6-8 nice -n9 python3 -B "$d/probe.py" "$w/$name" > "$w/$name.csv"
    python3 -B "$d/probe.py" "$w/$name.csv"
done
args=(order-sorted-127 order-sorted-8192 order-sorted-65536 sorted-sorted-65536 median-sorted-65536 order-ties-65536 order-scattered-65536 order-down-65536 order-late-65536)
mkdir "$w/tasks"
python3 -B "$d/measure.py" --inputs "$w/tasks" "${args[@]}"
for t in first ascending; do
    bash "$s/counters.sh" "$w/$t-counter" "$w/$t-jit" "$w/tasks/"*.yu
done
taskset -c 6-8 nice -n9 python3 -B "$d/measure.py" 16 "$w/first-jit" "$w/ascending-jit" "${args[@]}" > "$w/stats.csv"
python3 -B "$d/measure.py" 16 "$w/stats.csv"
```
