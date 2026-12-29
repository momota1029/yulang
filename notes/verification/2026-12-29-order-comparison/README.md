# 安定な昇順の添字を 8 通りで求める

[計画](plan.md)。[複数列の通常版](../2026-12-29-indexed-loops/README.md)と
[機械語版](../2026-12-29-native-indexed-loops/README.md)の時点で、次の対象を選ぶために測定した。
先頭を通常処理で確定する変更や比較命令をまとめる変更はまだ含めない。
[計測ドライバ](versus.py)、[全標本](buffers.csv)、[中央値・四分位範囲・最小と最大](buffers.txt)。

65,536 件の有限な binary64 を用意する。0 始まりの位置 i について、
`(313i² + 17i) mod m` の余りを使い、同値が多い場合は m = 1,021、散らばる場合は
m = 1,048,573 とした。昇順は i を 8 で割った商を使う。いずれも 448 を引いて
0.25 倍する。各処理系で位置の列を作る処理と安定な並べ替えを計時した。
入力作成と出力の検証は計時外。各回、Python の安定な昇順から作った添字列と全件照合し、
R は照合用の正解に 1 を加えた。C の `qsort` は同値の順序を保証しないため元の位置を
第 2 キーにした。

## 結果

通常版と JIT 版は別プロセス。各列は中央値、単位は ms。

| 処理系 | 実装 | 同値が多い | 散らばる | 昇順 |
|---|---|---:|---:|---:|
| Yuami | 通常の範囲ループ | 73.1767 | 71.0079 | 49.6202 |
| Yuami | JIT、生成時間込み | 17.5022 | 18.9245 | 10.9809 |
| NumPy | `argsort(kind="stable")` | 2.9332 | 5.0126 | 0.1645 |
| R | [order、radix](order.R) | 1.4802 | 1.9851 | 0.3711 |
| V8 | [Int32Array.sort](order.js) | 14.4525 | 17.1783 | 5.1130 |
| OCaml | [Array.stable_sort](order.ml) | 11.5856 | 12.7175 | 4.2540 |
| Rust | [sort_by](order.rs) | 1.6355 | 2.8679 | 0.2234 |
| C | [qsort](order.c) | 5.9589 | 7.7152 | 1.6251 |

この時点では JIT 版も全 3 入力で他の実装より遅い。とくに既に昇順の場合、
Yuami は同じ O(n log n) の全段を実行している。
Yuami では有限性の検査、初回の機械語生成と、遅延列を使う最初の 2 段も含む。
表現、添字幅、検査やアルゴリズムが異なるので、実装言語一般の差は推定できない。

## 条件と再現

WSL2、Core i7-12700、CPU 8。Rust 1.100.1、GCC 15.2.0、Python 3.14.4、
NumPy 2.3.5、R 4.5.2、Node v26.14.0、V8 14.6.202.34-node.58、OCaml 4.14.2。
Yuami は release、`syntax,pdf` と `syntax,pdf,jit`。C と Rust の単独版には
ホスト CPU の命令を許した。各 8 周の中で全処理系を全順序位置に 1 回ずつ置き、
予熱 8 周、本測定 40 周。各周で 1 回ずつ実行し、R と OCaml の壁時計は丸めを含む。
[計時](meter.tsv)は Python 親 1、本測定のワーカー 7 × 3、計 22 起動、31.45 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-order-comparison
m=$v/2026-12-29-native-indexed-loops
w=$(bash "$m/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-column-scans/build.sh" "$w" columns
bash "$m/build.sh" "$w" buffers
cd "$w/joint"
ulimit -s 65536
taskset -c 6-8 nice -n9 python3 -B "$d/versus.py" "$w/columns-rlib" "$w/buffers-jit" > "$w/result.csv"
python3 -B "$d/versus.py" "$w/result.csv"
```
