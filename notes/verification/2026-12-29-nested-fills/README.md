# 範囲の端で検査する入れ子の書き込み

[計画](plan.md)に従い、外側の各反復の最後が、有限区間の各整数と一定係数との積を
添字とする一つの代入なら、内側を一度に処理する。
[命令の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/lower/fill.rs)
では対象セル、係数、代入値が内側で不変であること、正常終了が外側の確定点であることを調べる。
区間が空なら積を計算しない。先頭と末尾の積が表現域と配列の範囲に収まる場合だけ
[通常版](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/portable.rs)と
[機械語](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/native/fill.rs)
で書き込む。係数の符号は問わない。内側の合計が 4,194,304 を超える
外側の項目は先頭から通常の実行に渡す。

[Stride.lean](Stride.lean) の両端の検査、展開した書き込み、空区間を `--trust=0` で確認した。
公理依存は順に `propext, Classical.choice, Quot.sound`、`propext`、なし。
機械語の命令選択やメモリの確保は対象外。
[部分列と失敗](../../../crates/yu-core/tests/cps_runtime/local_loops.rs)と
[長い反復](../../../crates/yu-core/tests/cps_runtime/local_loops/long.rs)で、
別名の保持、途中の添字エラー、両向きと係数 0、空の反復を検査した。
システムアロケータで [実行と観測](../2026-12-29-branching-tails/check.rs)を
Memcheck に通した。JIT 版でふるい 100,000 と上限 40,000 の 5 対照、
エラー 0 件、確実なリーク 0 バイト。

## 測定

[入力](marks.py)の `sieve` では提供された関数の引数を変え、配列の生成から答えの出力までを測った。
残りは準備後の書き込みを測り、表示後に配列全体を照合した。数値は添字の上限。
`dense` は係数 1、`stride` は 7、`reverse` は −3、いずれも 128 回。
`empty` は空の内側反復、`flat` は一重の更新。

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release `syntax,pdf` と
`syntax,pdf,jit`、キャッシュ無効。[通常版](plain.txt)と [JIT 版](jit.txt)は各 2 組予熱し、
ABBA と BAAB を交互に各 8 組。表は組内の 2 回を平均した後の中央値と短縮した組の数。
各記録に連続 4 組単位、5,000 回の再標本化による中央 95% を示す。多重比較補正なし。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `sieve-1000` | 0.183 → 0.015 | −91.62% | 16/16 | 0.171 → 0.014 | −91.99% | 16/16 |
| `sieve-10000` | 1.943 → 0.156 | −91.96% | 16/16 | 2.019 → 0.140 | −93.08% | 16/16 |
| `sieve-100000` | 19.561 → 1.094 | −94.41% | 16/16 | 16.450 → 1.079 | −93.44% | 16/16 |
| `sieve-400000` | 70.360 → 4.775 | −93.21% | 16/16 | 64.338 → 3.015 | −95.31% | 16/16 |
| `dense-4096` | 2.806 → 0.169 | −93.97% | 16/16 | 1.659 → 0.173 | −89.59% | 16/16 |
| `stride-4096` | 0.690 → 0.036 | −94.72% | 16/16 | 0.790 → 0.030 | −96.16% | 16/16 |
| `reverse-4096` | 1.445 → 0.064 | −95.57% | 16/16 | 1.135 → 0.081 | −92.86% | 16/16 |
| `dense-40000` | 25.917 → 6.205 | −76.06% | 16/16 | 7.210 → 3.343 | −53.64% | 16/16 |
| `stride-40000` | 3.595 → 0.713 | −80.18% | 16/16 | 2.497 → 0.787 | −68.48% | 16/16 |
| `reverse-40000` | 10.078 → 0.810 | −91.96% | 16/16 | 3.810 → 1.073 | −71.84% | 16/16 |
| `empty-40000` | 6.849 → 0.223 | −96.75% | 16/16 | 6.574 → 0.378 | −94.25% | 16/16 |
| `flat-40000` | 0.192 → 0.177 | −7.64% | 15/16 | 0.386 → 0.359 | −6.85% | 11/16 |

100,000 までのふるいでは、素数の個数は両方とも 9,592。
通常版の観測を[前](plain-before-counters.txt)と[後](plain-after-counters.txt)で比較すると、
局所反復の処理数は 193,078 から 293,077 に増え、途中で停止して通常の命令列に戻った回数が
1 から 0 に減った。JIT 版の[前](jit-before-counters.txt)と[後](jit-after-counters.txt)では
これらの処理数がそれぞれ機械語での反復数と一致する。
対照の一重の更新には、内側の書き込みをまとめる機会がない。

提供されたふるいを [CLI から実行](jit-cli.txt)したときは JIT 版で
18.809 → 0.367 ms。各プロセスの 5 回を予熱、その後の 10 回を採用して 3 周した。
全ての答えを照合し、[各回の時間](compare.csv)と[計測の合計](meter.tsv)を保存した。
計 62 起動、70.25 秒。メモリ検査を含め、ビルドと単体試験を除く。

## 再現

`EXAMPLES` に提供された比較用プログラムのディレクトリを絶対パスで指定する。
[共通スクリプト](../2026-12-29-word-counts/replay.sh)をリポジトリのルートから読む。

```bash
: "${EXAMPLES:?input directory}"
export EXAMPLES
source notes/verification/2026-12-29-word-counts/replay.sh
d=$v/2026-12-29-nested-fills
yuami_build_versions "$d" "$(mktemp -d)/work" store fills
driver="$d/marks.py"
keys=(sieve-{1000,10000,100000,400000} {dense,stride,reverse}-4096 {dense,stride,reverse,empty,flat}-40000)
python3 -B "$driver" --inputs "$w/inputs" "${keys[@]}"
for mode in jit rlib; do
    for t in store fills; do
        yuami_count_inputs "$t-$mode"
    done
    yuami_compare_inputs "$driver" "$mode" "store-$mode" "fills-$mode" default "${keys[@]}"
done
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/store-jit/yuami" "$w/fills-jit/yuami" sieve
bash "$base/link.sh" "$v/2026-12-29-branching-tails/check.rs" "$w/fills-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{sieve-100000,stride-40000,reverse-40000,empty-40000,dense-40000,flat-40000}.yu
```
