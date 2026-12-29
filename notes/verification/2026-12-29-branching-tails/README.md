# 分岐を含む数値の末尾再帰

[計画](plan.md)に沿い、[レジスタ機械](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/direct.rs)で
同じ閉じた関数の複数の辺をたどれるようにした。
[候補](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles.rs)
は機械ごとに最大 8 個。引数は整数か実数の 2〜8 個に限る。
末尾呼び出しが 8 回に達する実行を 128 回見た時点で、分岐の深さ 8、
命令の訪問数 96 までを調べる。失敗も記録し、同じ型では再生成しない。
生成したコードは 1 回に最大 2²⁰ 回の反復を扱う。深さを消費しない同じ根への
通常の呼び出しだけを進め、引数を一緒に確定する。
整数演算に失敗した場合は、その反復の先頭から従来の経路を使う。

[Loop.lean](Loop.lean) では、成功した遷移の一致と、
確定前の棄却が入力状態を保つという前提での再開を扱う。
`--trust=0` で `resume` の公理依存は空、`declined` は `propext`。
生成コードとソースの対応全般はこの補題の範囲外。
[4 件の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/tests.rs)
で、引数の同時更新、失敗、NaN のビット、負のゼロ、未実行の枝の作用、
除算失敗時の出力と深さを確認した。
[実行と観測](check.rs)の両方をシステムアロケータで Memcheck に通した
（3,000 個の整数と 64×64 点、エラー 0、確実なリーク 0 バイト）。
[観測の回数](jit-before-counters.txt)は全 8 入力で前後一致する。
観測中はこの機械語を使わない。

## 1 回の実行

WSL2、Core i7-12700 の CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`、
キャッシュ無効。入力ごとに事前コンパイルしたプログラムを新しい機械で実行し、
機械語の準備と出力の作成を含めた。正答は [Python](sizes.py) で別計算した。
2 組予熱後に ABBA と BAAB を各 8 組、組内は版ごとの 2 回の平均、表は中央値。
[要約](jit.txt)に範囲、組ごとの時間差、連続 4 組ずつ 5,000 回再標本化した
増減率の中央 95% を、[CSV](jit.csv) に予熱も含む各回の ns を載せた。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `collatz-16` | 0.015 → 0.015 | −1.66% | 10/16 |
| `collatz-256` | 0.953 → 0.913 | −4.15% | 6/16 |
| `collatz-3000` | 18.372 → 2.407 | −86.90% | 16/16 |
| `collatz-12000` | 78.536 → 6.721 | −91.44% | 16/16 |
| `mandel-8` | 0.276 → 0.281 | +1.83% | 3/16 |
| `mandel-32` | 4.716 → 2.320 | −50.81% | 16/16 |
| `mandel-64` | 21.404 → 3.939 | −81.60% | 16/16 |
| `mandel-128` | 76.243 → 11.805 | −84.52% | 16/16 |

[対照](jit-pairs.txt)（[生値](jit-pairs.csv)）では `fib` が +10.84%、
`queens` が +5.59%、小さい 8×8 も +1.83% だった。
短い呼び出しを含めて 48 組に増やした [再測定](repeat.txt)（[生値](repeat.csv)）
では順に +3.16%、+2.72%、+2.53%。いずれも再標本化した範囲に 0 を含み、
小さい入力の改善や同等性は主張できない。3,000 個と 64×64 点ではそれぞれ
−86.09%、−75.66%、双方とも 48/48 組で短縮した。

## プログラム内の時計

提供された呼び出しを同じプログラム中で繰り返した。
最初の 5 回を予熱とし、10 回 × 3 プロセスの中央値を比較した。
表示を含み、機械の初期化や入力のコンパイルは含まない。
[各回](compare.csv)の答えを全件確認した。
[要約](jit-cli.txt)で `collatz` は 14.845 → 1.233 ms、
`mandel` は 19.116 → 2.198 ms。
[計時記録](meter.tsv)は前後の観測、再測定と Memcheck を含め 63 起動、144.63 秒。

## 再現

`EXAMPLES` は提供された比較用プログラムのディレクトリを絶対パスで指定する。
[比較の準備](../2026-12-29-word-counts/README.md)と同じ依存関係を使う。

```bash
set -eu
: "${EXAMPLES:?input folder}"
v=$PWD/notes/verification
d=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" maps cycles
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(collatz-{16,256,3000,12000} mandel-{8,32,64,128})
mkdir "$w/inputs"
python3 -B "$d/sizes.py" --inputs "$w/inputs" "${keys[@]}"
for t in maps cycles; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/maps.txt" "$w/cycles.txt"
bins=("$w/maps-jit" "$w/cycles-jit")
taskset -c 6-8 python3 -B "$d/sizes.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$d/sizes.py" "$w/jit.csv"
taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak fib queens trees sieve > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 6-8 python3 -B "$d/repeat.py" "${bins[@]}" > "$w/repeat.csv"
python3 -B "$d/repeat.py" "$w/repeat.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/maps-jit/yuami" "$w/cycles-jit/yuami" collatz mandel
bash "$base/link.sh" "$d/check.rs" "$w/cycles-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{collatz-3000,mandel-64}.yu
```
