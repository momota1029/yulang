# 割り切れるかどうかを下位ビットで調べる

[事前の検討](plan.md)と[実数の分岐](../2026-12-29-real-predicates/README.md)に続き、
[機械語を作る段階](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lower.rs)
で直後の命令を一つ見る。除数の絶対値が 2 以上の 2 の冪、次が余りと 0 の等値比較、
その比較が余りのレジスタを上書きするときに限り、符号なしの絶対値から 1 を引いた
マスクとの論理積を使う。負の被除数でも 0 かどうかが一致する。
比較命令に直接飛び込む辺には、その辺で生きている値を渡す。

[RemainderTest.lean](RemainderTest.lean) の `raw` と `zero` はこの条件で
下位ビットと余りのゼロ判定の対応を扱う。`--trust=0` で検査し、両方の依存公理は
`propext`、`Classical.choice`、`Quot.sound`。実際の命令の認識と機械語生成は証明の外にある。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/tests.rs)
では上書き、両方向の比較、定数と非定数、負数の分岐を調べた。

## 同一条件の前後比較

[実行時間](jit.txt)（[各回](jit.csv)）は CPU 8 で同一入力の実行を前後または後前と
折り返す 16 組。新しい機械ごとのコード生成を含む。答えを毎回照合した。
`collatz` の上限 256 は 0.958 → 0.887 ms、3,000 は 1.829 → 1.692 ms、
12,000 は 4.683 → 4.204 ms。上限 16 ではどちらも 0.028 ms。
[個別の分岐](branch.txt)（[各回](branch.csv)、[入力](branches.py)）は被除数を
負から正まで動かす。1,024 の場合、除数 8 は −15.49%、0 を左に置いた除数 4 は
−18.15%。式 `-8` は乗算を介して実行時に渡り、この短縮の対象から外れた。
5 による除算と余りの −1 との比較も従来の処理を通る。
[対照](jit-pairs.txt)（[各回](jit-pairs.csv)）では `tak` が +2.75%、`fib` が +6.26%。
この測定での再標本化区間はどちらも正であり、対照も含めた一律の改善は見られない。

[観測](jit-before-counters.txt)は 15 入力で変更前後が一致した。観測時は通常の命令を通る。
Memcheck は `collatz-3000`、`mandel-64`、各分岐の 1,024 でエラー 0、確定リーク 0。
[計時の記録](meter.tsv)は集計用 Python なども含む 205 起動、352.54 秒。

## ほかの処理系との比較

[手順と限界](../2026-12-29-runtime-comparison/README.md)に従い元の入力を使い、
各実装を 3 回起動した。各回の最初の 5 件を除いた合計 45 件の中央値を ms で示す。
表示を含む各プログラム内の時計で測っている。[各回](compared/total.csv)と
[集計](compared/summary.csv)を残した。Yuami だけの[別測定](compare.csv)では
`collatz` は 0.741 → 0.702 ms、`mandel` は 0.285 → 0.298 ms。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.802 | 0.688 | 0.358 | 0.708 | 0.798 | 1.024 | 17.123 | 12.337 |
| `mandel` | 0.302 | 0.292 | 0.207 | 0.654 | 0.227 | 0.227 | 10.064 | 11.416 |

[区間実行](../2026-12-29-range-calls/README.md)から実数とビット検査を両方加えた比較も行った。
[各回](together/total.csv)と[集計](together/summary.csv)の通り、計時単位が短い。
とくに別の組の僅差から実装間の優劣を固定することは難しい。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.795 | 0.654 | 0.338 | 0.660 | 0.771 | 1.022 | 16.964 | 12.220 |
| `mandel` | 0.446 | 0.316 | 0.194 | 0.500 | 0.219 | 0.261 | 8.918 | 11.014 |
| `fib` | 1.256 | 1.414 | 0.678 | 1.273 | 2.883 | 2.414 | 30.128 | 21.113 |
| `tak` | 0.145 | 0.154 | 0.105 | 0.104 | 0.253 | 0.304 | 2.446 | 2.357 |

## 再現

`EXAMPLES` は提供された比較用プログラムを含むディレクトリの絶対パス。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-29-remainder-tests
prior=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" batch local test
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(collatz-{16,256,3000,12000} mandel-64)
tests=({positive,negative,odd,reverse,value}-{8,1024})
mkdir "$w/inputs" "$w/compared" "$w/together"
python3 -B "$prior/sizes.py" --inputs "$w/inputs" "${keys[@]}"
python3 -B "$d/branches.py" --inputs "$w/inputs" "${tests[@]}"
for t in local test; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/local.txt" "$w/test.txt"
bins=("$w/local-jit" "$w/test-jit")
taskset -c 8 python3 -B "$prior/sizes.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prior/sizes.py" "$w/jit.csv"
taskset -c 6-8 python3 -B "$d/branches.py" "${bins[@]}" "${tests[@]}" > "$w/branch.csv"
python3 -B "$d/branches.py" "$w/branch.csv"
taskset -c 8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak fib queens trees sieve > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/local-jit/yuami" "$w/test-jit/yuami" collatz mandel
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" collatz mandel --run "$w/languages" "$w/local-jit/yuami" "$w/test-jit/yuami"
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/together" collatz mandel fib tak --run "$w/languages" "$w/batch-jit/yuami" "$w/test-jit/yuami"
bash "$base/link.sh" "$prior/check.rs" "$w/test-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{collatz-3000,mandel-64}.yu "$w/inputs/"*-1024.yu
```
