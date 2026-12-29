# 確かに割り切れる分岐だけで除算を短くする

[方針](plan.md)と[下位ビットの検査](../2026-12-29-remainder-tests/README.md)
をもとに、[命令生成](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lower.rs)
で剰余のゼロ判定が成功した先へ、元の被除数と判明した 2 の冪を引き継ぐ。
その値を同じか小さい正の 2 の冪で割るときだけ算術右シフトを使う。
レジスタを上書きしても混同しないように、生成途中の値の同一性を比較する。
偽の分岐、別の値、さらに大きい冪や奇数による除算を区別する
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/tests.rs)
を追加した。

[DivisiblePath.lean](DivisiblePath.lean) の `quotient` は、割り切れるときの
符号付きの商とシフトの対応についての補題。`--trust=0` で検査した。
依存公理は `propext`、`Classical.choice`、`Quot.sound`。生成する分岐全体への適用は未証明。

## 計測

[前段と同じ手順](../2026-12-29-remainder-tests/README.md)で CPU 8 を使い、
[入力ごとに新しい実行環境](jit.txt)（[各回](jit.csv)）を使った。
`collatz` は上限 3,000 で 1.498 → 1.406 ms、12,000 で 4.353 → 4.187 ms。
短くなった組数は順に 14/16 と 15/16。再標本化区間は前者が −16.00〜+0.57%、
後者が −4.96〜−1.85%。[分岐ごとの計算](branch.txt)（[各回](branch.csv)、
[生成](quotients.py)）では 8 で割り切れる場合の 8 による除算は −3.53%、
2 による除算は −4.06%。[対照](jit-pairs.txt)（[各回](jit-pairs.csv)）の
`fib` は中央値が +6.72% になったが、対応する差の中央値は −0.060 ms だった。

[観測](jit-before-counters.txt)は 17 入力で前後が一致した。
Memcheck で `collatz-3000`、`mandel-64` と分岐 6 種の各 1,024 を調べ、
エラー 0、確定リーク 0。[計時](meter.tsv)は 210 起動、299.49 秒。
分岐の集計用プログラムはほかの計測との重複を避けるため、サンプル取得前に一時停止した。
合計秒数にはその待ち時間も含む。

## 各プログラム内での時間

元の入力を使い、[同じ実装群](../2026-12-29-runtime-comparison/README.md)
を 3 周、各回 5 件の予熱後に 10 件測った。表は 45 件の中央値、単位は ms。
Yuami 同士の[別測定](compare.csv)では `collatz` が 0.693 → 0.574 ms、
`mandel` が 0.300 → 0.306 ms だった。

[全記録](compared/total.csv)と[集計](compared/summary.csv)では `mandel` が遅くなった。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.672 | 0.640 | 0.341 | 0.655 | 0.801 | 0.975 | 15.937 | 11.768 |
| `mandel` | 0.282 | 0.330 | 0.195 | 0.435 | 0.233 | 0.246 | 9.925 | 17.029 |

同じバイナリのまま、同じ乱数の種と入力を使って組全体をさらに 2 回測った。
[2 回目](repeat1/total.csv)と[3 回目](repeat2/total.csv)の中央値は次の通り。
`collatz` の短縮幅には揺れがある。`mandel` は 3 回中 2 回で遅く、
この例には対象の除算がない。コードの配置や実行条件ごとの寄与を切り分けていない。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.711 | 0.607 | 0.280 | 0.773 | 0.796 | 1.032 | 17.223 | 11.651 |
| `mandel` | 0.303 | 0.336 | 0.255 | 0.472 | 0.228 | 0.250 | 10.391 | 10.722 |

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.611 | 0.440 | 0.333 | 0.525 | 0.590 | 0.902 | 14.992 | 11.173 |
| `mandel` | 0.265 | 0.263 | 0.182 | 0.371 | 0.211 | 0.210 | 9.263 | 10.053 |

## 再現

`EXAMPLES` は提供された比較用プログラムを含むディレクトリの絶対パス。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-29-divisible-paths
prior=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" test exact
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(collatz-{16,256,3000,12000} mandel-64)
tests=({equal,smaller,larger,odd,offset,opposite}-{8,1024})
mkdir "$w/inputs" "$w/compared" "$w/repeat1" "$w/repeat2"
python3 -B "$prior/sizes.py" --inputs "$w/inputs" "${keys[@]}"
python3 -B "$d/quotients.py" --inputs "$w/inputs" "${tests[@]}"
for t in test exact; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/test.txt" "$w/exact.txt"
bins=("$w/test-jit" "$w/exact-jit")
taskset -c 8 python3 -B "$prior/sizes.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prior/sizes.py" "$w/jit.csv"
taskset -c 6-8 python3 -B "$d/quotients.py" "${bins[@]}" "${tests[@]}" > "$w/branch.csv"
python3 -B "$d/quotients.py" "$w/branch.csv"
taskset -c 8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak fib queens trees sieve > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/test-jit/yuami" "$w/exact-jit/yuami" collatz mandel
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" collatz mandel --run "$w/languages" "$w/test-jit/yuami" "$w/exact-jit/yuami"
for output in repeat1 repeat2; do
    taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/$output" collatz mandel --run "$w/languages" "$w/test-jit/yuami" "$w/exact-jit/yuami"
done
bash "$base/link.sh" "$prior/check.rs" "$w/exact-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{collatz-3000,mandel-64}.yu "$w/inputs/"*-1024.yu
```
