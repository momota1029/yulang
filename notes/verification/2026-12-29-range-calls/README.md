# 整数区間に沿う閉じた末尾呼び出し

[測定前の方針](plan.md)に沿って、[再帰の検討](../2026-12-29-repeated-search/versions.sh)
の `near` から `batch` を作った。[再現用の差分](versions.sh)にはこの変更だけを載せた。

[入口](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/bounds.rs)で
両端を検査した整数区間について、各項でセルの読み出し、閉じた関数の呼び出し、整数の
加減乗算と同じセルへの格納だけが並ぶ場合を扱う。先頭の読み出しと終端での格納を除き、
反復と内側の末尾呼び出しを一つの関数内で実行する。
[引数](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/lower/actuals.rs)
は定数、外側の読み取り専用の数と反復変数に依存する。セルに依存する引数は扱わない。
元の計算順を守り、演算の順序交換や再結合は行わない。

[実行ごとの記録](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/range.rs)
は最大 8 地点。8 項以上の区間を数えて合計 128 項で生成を試みる。
反復数と呼び出しの予算にはそれぞれ上限がある。
開始位置、長さ、セル、全キャプチャ、幅の証拠と残りの深さを毎回確認する。
外側のループは入力の長さと内側の遷移総数に比例し、作業領域は要素数によらない。
JIT が使えない場合や予算切れ、整数の桁あふれでは、途中の合計や消費した回数を公開せず、
元の反復を実行する。観測とデバッグでは従来の処理を使う。

## 範囲と確認

[RangeCalls.lean](RangeCalls.lean)では、一回の呼び出しと更新が成功したときの対応を
仮定して、区間の合計と全体を確定する条件を示した。`--trust=0` で検査し、
`advance` と `entire` が依存する公理は `propext` と `Quot.sound`。
ソースの判定、Cranelift と生成コードには別途検証が要る。

[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/range/tests.rs)
で途中の失敗、出力を伴う枝、末尾以外の再帰、負の先頭、引数が定数だけの場合、
リスト化した整数列の末尾が 64 ビットに収まらない場合、行をまたいだ引数更新と深さを検査した。
32 × 32 点では初めの 3 行を通常実行し、29 行分が完了して合計は 17,888。
[観測](jit-before-counters.txt)は 8 種類で変更前後が一致した。
[メモリ検査](../2026-12-29-branching-tails/check.rs)で 3,000 個の整数と
64 × 64 点をそれぞれ実行・観測し、Memcheck の検出エラーは 0、
確実なリークと間接的なリークはともに 0 バイトだった。

## 1 回ごとに新しい機械で実行

Core i7-12700 の WSL2、CPU 8、release、`syntax,pdf,jit`。
ファイルと型の処理を済ませ、機械語を作る時間を含めた。
[独立な計算](../2026-12-29-branching-tails/sizes.py)と結果を照合し、
順序を均等に割り当てた 16 組を比較した。[各回](jit.csv)と[要約](jit.txt)を添えた。

| 入力 | 変更前 (ms) | 変更後 (ms) | 変化 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 整数列 16 | 0.042 | 0.043 | +3.61% | 10/16 |
| 整数列 256 | 1.475 | 0.969 | −34.29% | 16/16 |
| 整数列 3,000 | 3.130 | 1.584 | −49.39% | 16/16 |
| 整数列 12,000 | 8.666 | 4.252 | −50.94% | 16/16 |
| 複素平面 8 × 8 | 0.507 | 0.523 | +3.19% | 7/16 |
| 複素平面 32 × 32 | 3.450 | 1.431 | −58.52% | 16/16 |
| 複素平面 64 × 64 | 5.300 | 1.544 | −70.86% | 16/16 |
| 複素平面 128 × 128 | 15.321 | 2.630 | −82.83% | 16/16 |

最小の 2 入力は生成の閾値に届かず、再標本化した区間にも 0% が入る。
[対照](jit-pairs.txt)（[各回](jit-pairs.csv)）では `trees` が +5.25%、
`sieve` が +2.08% で、両方の区間に 0% が入る。`fib` は −10.38% だった。
対象のループを通らない処理の変化をこの手法の効果に含めない。
[別に測ったプログラム内の時計](compare.csv)では
[整数列が 1.932 → 0.718 ms、複素平面が 3.172 → 0.443 ms](jit-cli.txt)。

## 同じ入力での言語間比較

[手順](../2026-12-29-runtime-comparison/plan.md)と
[比較用スクリプト](../2026-12-29-runtime-comparison/compare_jit.py)を使い、
2 入力 × 8 実装 × 3 周 × 15 回の 720 個の答えを検査した。整数列は 215,063、
複素平面は 71,171。各プロセスの最初の 5 回を除く 30 回の中央値を ms で示す。
Yuami はプログラム中の時計を使い、値の表示を含む。初期化や表示の位置は各入力に従う。
[生値](compared/total.csv)と[分布](compared/summary.csv)に各周の記録がある。

| 入力 | JIT 変更前 | JIT 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `collatz` | 1.910 | 0.691 | 0.309 | 0.560 | 0.650 | 0.967 | 15.044 | 10.791 |
| `mandel` | 2.778 | 0.389 | 0.198 | 0.465 | 0.191 | 0.262 | 8.702 | 9.340 |

[計測記録](meter.tsv)には集計プロセス、観測とメモリ検査も含め 93 起動、179.46 秒を記録した。
2 入力 × 8 実装の比較欄は実際の 48 起動に親プロセスを加えて集計した。

## 再現

`EXAMPLES` に提供された比較用プログラムの場所を絶対パスで指定する。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-29-range-calls
prior=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" near batch
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(collatz-{16,256,3000,12000} mandel-{8,32,64,128})
mkdir "$w/inputs" "$w/compared"
python3 -B "$prior/sizes.py" --inputs "$w/inputs" "${keys[@]}"
for t in near batch; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/near.txt" "$w/batch.txt"
bins=("$w/near-jit" "$w/batch-jit")
taskset -c 8 python3 -B "$prior/sizes.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prior/sizes.py" "$w/jit.csv"
taskset -c 8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak fib queens trees sieve > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/near-jit/yuami" "$w/batch-jit/yuami" collatz mandel
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" collatz mandel --run "$w/languages" "$w/near-jit/yuami" "$w/batch-jit/yuami"
bash "$base/link.sh" "$prior/check.rs" "$w/batch-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{collatz-3000,mandel-64}.yu
```
