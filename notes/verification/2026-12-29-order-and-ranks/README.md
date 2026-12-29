# 整列・順位・中央値を組み合わせた確認

[計画](plan.md)と[両端の復元](versions.sh)。`2b6e0a0cfd` を基準とし、
[逆転の検出](../2026-12-29-ascending-order/README.md)、
[整列済みの先頭](../2026-12-29-sorted-prefix/README.md)、
[同順位](../2026-12-29-tied-ranks/README.md)、
[比較命令](../2026-12-29-comparison-targets/README.md)、
[条件付き代入](../2026-12-29-ignored-branch/README.md)、
[一定値の列](../2026-12-29-range-fill/README.md)をまとめて適用した。
別途行った[連長と生存曲線の修正](../2026-12-29-run-labels/README.md)は計時に含めていない。

## Yuami の前後比較

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、通常版 `syntax,pdf` と
`syntax,pdf,jit`。[入力](../2026-12-29-ascending-order/measure.py)の準備後、
`say 0` から `say 1` まで。呼び出し中に機械語を作る時間は含む。
表示と出力全体の照合は計時外。予熱 2 組、ABBA と BAAB を各 8 組混ぜた
16 組。組内 2 回の平均の中央値、単位は ms。
[通常版](plain.csv)の[範囲と対の差](plain.txt)、
[JIT 版](jit.csv)の[範囲と対の差](jit.txt)。異なる実験の絶対時間は直接比較しない。

| 処理と列 | 件数 | 通常版 前 → 後 | 変化 | JIT 版 前 → 後 | 変化 | JIT で短縮した組 |
|---|---:|---:|---:|---:|---:|---:|
| 添字、昇順 | 127 | 0.634 → 0.027 | −95.75% | 0.555 → 0.024 | −95.68% | 16/16 |
| 同上 | 8,192 | 5.871 → 0.048 | −99.19% | 4.584 → 0.048 | −98.95% | 16/16 |
| 同上 | 65,536 | 56.644 → 0.254 | −99.55% | 10.431 → 0.607 | −94.18% | 16/16 |
| 添字、末尾で逆転 | 65,536 | 55.943 → 6.036 | −89.21% | 10.040 → 3.791 | −62.24% | 16/16 |
| 添字、同順位多数 | 65,536 | 68.992 → 53.486 | −22.48% | 15.867 → 15.222 | −4.06% | 11/16 |
| 添字、分散 | 65,536 | 70.244 → 57.977 | −17.46% | 18.268 → 16.980 | −7.05% | 11/16 |
| 添字、降順 | 65,536 | 52.827 → 39.388 | −25.44% | 9.504 → 8.139 | −14.37% | 12/16 |
| 順位、同順位多数 | 65,536 | 90.832 → 54.531 | −39.97% | 40.643 → 15.751 | −61.24% | 16/16 |
| 順位、分散 | 65,536 | 119.181 → 58.195 | −51.17% | 67.491 → 18.052 | −73.25% | 16/16 |
| 順位、昇順 | 65,536 | 73.039 → 4.008 | −94.51% | 35.685 → 5.423 | −84.80% | 16/16 |
| 順位、全同値 | 65,536 | 53.422 → 0.460 | −99.14% | 10.856 → 0.852 | −92.15% | 16/16 |
| 中央値、昇順 | 65,536 | 51.238 → 0.284 | −99.45% | 9.971 → 0.701 | −92.97% | 16/16 |
| 中央値、同順位多数 | 65,536 | 67.250 → 53.763 | −20.05% | 14.410 → 14.912 | +3.48% | 7/16 |
| 整列値、同順位多数 | 65,536 | 69.946 → 57.359 | −18.00% | 16.096 → 14.564 | −9.52% | 11/16 |

通常版は 14 ケースで全組短縮。両版で順位と整列済みの列の差が大きい。
JIT 版の添字の同順位多数・降順と、同順位多数の中央値では、
[対を保つ再抽出](../2026-12-28-paths-time/summary.py)の中央 95% が 0 をまたいだ。
別途 [edge.py](../2026-12-29-sorted-prefix/edge.py) が作る 418 列・53,076 件の
公開関数 `order` と `rank` の結果を 4 版すべてで照合した。

## 65,536 件の安定な添字列

[前回と同じ入力・版・処理](../2026-12-29-order-comparison/README.md)を使い、
Yuami の 2 版を今回の変更後に差し替えた。[ドライバ](../2026-12-29-order-comparison/versus.py)、
[全標本](versus.csv)、[四分位範囲と最小・最大](versus.txt)。
各処理系を 8 周の中で全順序位置に 1 回ずつ置く。予熱 8 周、本測定 40 周の中央値、
単位は ms。全出力を各回検査する。R は 1 始まりの添字、C は元の添字を第 2 キーにする。

| 実装 | 同順位多数 | 分散 | 昇順 |
|---|---:|---:|---:|
| Yuami 通常版 | 58.6931 | 59.6814 | 0.2039 |
| Yuami JIT 版 | 15.1026 | 17.5325 | 0.5403 |
| NumPy | 3.4025 | 6.0427 | 0.1929 |
| R | 1.8572 | 2.7076 | 0.4501 |
| V8 | 17.0878 | 21.6817 | 6.5488 |
| OCaml | 12.9546 | 16.7210 | 5.6260 |
| Rust | 1.8837 | 3.6531 | 0.2903 |
| C | 7.0197 | 9.3177 | 1.9352 |

昇順では通常版と NumPy の四分位範囲が重なる。JIT 版は同順位多数と分散で
V8 より短い中央値を記録したが、OCaml、C、NumPy、R、Rust には届いていない。
アルゴリズム、データ表現、検査と機械語生成の費用は異なる。
処理系の一般的な優劣や、違う負荷で同じ順位になることは示さない。
[計時](meter.tsv)は前後比較 29 起動ずつと他言語比較 22 起動、計 80 起動、162.63 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-order-and-ranks
m=$v/2026-12-29-ascending-order/measure.py
c=$v/2026-12-29-order-comparison/versus.py
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" old current
bash "$v/2026-12-29-column-scans/build.sh" "$w" old current
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
python3 -B "$v/2026-12-29-sorted-prefix/edge.py" "$w/public"
args=(order-{sorted-127,sorted-8192,sorted-65536,late-65536,ties-65536,scattered-65536,down-65536} rank-{ties,scattered,sorted,same}-65536 median-{sorted,ties}-65536 sorted-ties-65536)
for mode in jit rlib; do
    for name in old current; do
        for f in "$w/public/"*.yu; do
            "$w/$name-$mode/yuami" run --depth 65536 "$f" > "$w/got"
            cmp "$w/got" "${f%.yu}.out"
        done
    done
    taskset -c 6-8 nice -n9 python3 -B "$m" 16 "$w/old-$mode" "$w/current-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$m" 16 "$w/$mode.csv"
done
taskset -c 6-8 nice -n9 python3 -B "$c" "$w/current-rlib" "$w/current-jit" > "$w/versus.csv"
python3 -B "$c" "$w/versus.csv"
```
