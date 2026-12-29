# 実数を外へ渡さない末尾呼び出しの NaN

[測定前の見通し](plan.md)に沿って、[区間に沿う末尾呼び出し](../2026-12-29-range-calls/README.md)
の `batch` と [変更後](versions.sh) の `local` を比べた。
[生成時](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lower.rs)
に、成功すると整数か真偽値を返し、失敗なら途中のレジスタを捨てる閉じた計算で、
演算ごとの NaN のビット列の統一を省く。実数からの比較では NaN が順序を持たない性質を
使う。浮動小数点の計算順、符号付きゼロ、演算数の上限には触れない。
実数の返却やレジスタの書き戻しを伴う独立したループは対象から外した。

[DiscreteExit.lean](DiscreteExit.lean) の `same` は、NaN のビット列を統一する射影と
各演算の可換性を仮定したとき、回数制限と離散値の結果が一致することを示す。
`--trust=0` で通し、依存する公理はなかった。各演算の性質と機械語の生成は仮定の外にある。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/range/tests.rs)
は 0、負の 0、NaN、無限大を受け取り、差と積を再帰へ渡す例を含む。
[観測](jit-before-counters.txt)は 8 入力で一致した。
これらの境界例と整数列 3,000 件、複素平面 64 × 64 点を Memcheck で実行・観測し、
エラー 0、確実なリークと間接的なリークはともに 0 バイトだった。

## 実行ごとに機械語を生成する場合

Core i7-12700、WSL2、CPU 8、release、`syntax,pdf,jit`。
入力の処理と型検査を済ませ、前後の順序を均等にした 16 組。
[各回](jit.csv)と[全結果](jit.txt)のうち、中央値、短縮した組の数を示す。

| 入力 | 変更前 (ms) | 変更後 (ms) | 変化 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 複素平面 8 × 8 | 0.481 | 0.456 | −5.13% | 9/16 |
| 複素平面 32 × 32 | 1.409 | 1.295 | −8.09% | 12/16 |
| 複素平面 64 × 64 | 1.503 | 1.309 | −12.93% | 14/16 |
| 複素平面 128 × 128 | 2.455 | 2.008 | −18.23% | 15/16 |
| 整数列 3,000 | 1.126 | 1.110 | −1.46% | 7/16 |
| 整数列 12,000 | 5.859 | 7.101 | +21.19% | 7/16 |

複素平面の後ろ 3 入力では差の再標本化区間が 0% をまたがない。
対照の整数列 12,000 は −4.72〜+42.49% の幅があり、増減を決められない。
[対照の再帰](jit-pairs.txt)（[各回](jit-pairs.csv)）では `fib` が +6.88%、
区間 +0.75〜+10.66%。変更した浮動小数演算に入らない例でも差が出た。
[別の順番で測ったプログラム内の時計](compare.csv)では
[整数列が 0.719 → 0.658 ms、複素平面が 0.432 → 0.222 ms](jit-cli.txt)。

## 同じ答えを出す各実装との比較

[比較手順](../2026-12-29-runtime-comparison/README.md)に沿って
整数列は 215,063、複素平面は 71,171 と照合した。各実装で 15 回のうち最初の 5 回を除き、
3 周分の 30 回の中央値を ms で示す。[各回](compared/total.csv)と
[周ごとの分布](compared/summary.csv)に集計の元を残した。
Yuami の区間は表示までを含み、初期化と表示の範囲は各言語の入力に従う。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 0.645 | 0.746 | 0.350 | 0.610 | 0.694 | 0.969 | 34.955 | 28.466 |
| `mandel` | 0.377 | 0.266 | 0.188 | 0.432 | 0.204 | 0.242 | 20.074 | 22.250 |

整数列ではこの比較と前述の測定で増減の方向が揃わない。
複素平面では 2 種の時計と生成を含む測定で短縮が見られた。
[記録](meter.tsv)は比較の親プロセスと観測、メモリ検査も含めて 93 起動、271.97 秒。

## 再現

`EXAMPLES` に提供された比較用プログラムの場所を絶対パスで指定する。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-29-real-predicates
prior=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" batch local
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(collatz-{16,256,3000,12000} mandel-{8,32,64,128})
mkdir "$w/inputs" "$w/compared"
python3 -B "$prior/sizes.py" --inputs "$w/inputs" "${keys[@]}"
for t in batch local; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/batch.txt" "$w/local.txt"
bins=("$w/batch-jit" "$w/local-jit")
taskset -c 8 python3 -B "$prior/sizes.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prior/sizes.py" "$w/jit.csv"
taskset -c 8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak fib queens trees sieve > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/batch-jit/yuami" "$w/local-jit/yuami" collatz mandel
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" collatz mandel --run "$w/languages" "$w/batch-jit/yuami" "$w/local-jit/yuami"
bash "$base/link.sh" "$prior/check.rs" "$w/local-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{collatz-3000,mandel-64}.yu "$d/cases/"*.yu
```
