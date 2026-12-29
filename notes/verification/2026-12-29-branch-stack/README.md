# 非末尾の子を持つ整数の再帰

[計画](plan.md)に従い、[末尾呼び出しの機械語](../2026-12-29-branching-tails/README.md)
を拡張した。関数内のすべての経路を調べ、2〜8 引数の閉じた関数で、子を計算した後に
親の続きを実行する呼び出しを扱う。引数と結果は 64 ビット符号付き整数に限定する。
同じ関数への呼び出しでも、根の識別子と深さの課金が一致しなければ選ばない。
末尾の辺は 0、戻り先を保留する辺は 1 の消費を要求する。

[戻り先の保管](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lower/stack.rs)
には専用の配列を使う。戻り先は最大 8 か所、1 段はラベルと 15 語までの生きた値。
段数は残りの深さと 256 の小さい方まで。成功時だけ結果を 1 個受け取る。
整数の範囲、深さ、呼び出しの回数制限（2²⁰）を越えたときは、
保留中の段も破棄し、同じ入力を通常の機械へ戻す。その機械での再試行を止める。
作用や未対応の命令があれば、実行されない枝にあっても生成を見送る。

[Stack.lean](Stack.lean) は各分解が値を保存するという前提で、
続きの列を含めた完了と棄却、深さと退避先の添字を扱う。
`--trust=0` で `completed` と `fallback` の公理依存は空、
`spill` は `propext, Quot.sound`、`depth` はこれらと `Classical.choice`。
生成した機械語や Rust の呼び出し規約自体は証明の対象外。
[実行テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/tests.rs)
で兄弟間の復元、複数の戻り先、深さの境界、効果の棄却、桁あふれ、
燃料切れ、ゼロ除算時の出力を照合する。

## 1 回の実行

WSL2、Core i7-12700 の CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`、
キャッシュ無効。入力ごとに事前コンパイルを済ませ、新しい機械での実行時間を比べた。
機械語の準備と出力の作成を含む。[入力生成](trees.py)で正答を別計算する。
`tak-n` は引数 (3n, 2n, n)、`sum-n` は深さ n の 2 分岐、
`binomial-n` は中央の二項係数、`three-n` は深さ n の 3 分岐。
[前後の観測](jit-before-counters.txt)は全 19 件で一致した。観測中は従来と同じ命令を実行する。

最初は [8,192 回](early.txt) の非末尾の自己呼び出しでコンパイルした
（[生値](early.csv)）。総呼び出し 9,841 回の `three-8` では
0.311 → 0.692 ms、16 組すべてで遅くなった。[12,288 回](late.txt) まで遅らせると、同じ例は −8.94% だった一方、
`binomial-16` は +15.26% だった（[生値](late.csv)）。
最終版では直接実行中に 2 引数以上の非末尾呼び出しを数え、
10,240 回の時点で自己呼び出しかを調べる。成功後は次の子から調べ、
棄却後はその直接実行中の判定を抑える。短い呼び出しごとに根を検査する費用を避ける。
入力の選び直しは行っていない。この調整で使った入力自体を評価にも使っている。
試作時の対照は [初版](early-pairs.txt) と [第 2 版](late-pairs.txt)、
CLI の生値も [初版](early-cli.csv) と [第 2 版](late-cli.csv) に保存した。
[要約](jit.txt)は 2 組予熱後に ABBA と BAAB を各 8 組、
同じ版の 2 回の平均の中央値。連続 4 組ずつ 5,000 回再標本化した
増減率の中央 95% と [各回の ns](jit.csv) を併記した。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `tak-3` | 0.009 → 0.009 | −0.75% | 9/16 |
| `tak-4` | 0.049 → 0.048 | −1.49% | 6/16 |
| `tak-5` | 0.282 → 0.285 | +1.17% | 8/16 |
| `tak-6` | 1.703 → 0.853 | −49.93% | 16/16 |
| `tak-7` | 15.002 → 1.360 | −90.93% | 16/16 |
| `sum-8` | 0.015 → 0.016 | +6.67% | 3/16 |
| `sum-12` | 0.246 → 0.253 | +2.96% | 4/16 |
| `sum-14` | 1.012 → 0.662 | −34.61% | 16/16 |
| `sum-17` | 12.048 → 1.113 | −90.76% | 16/16 |
| `sum-19` | 48.418 → 2.278 | −95.30% | 16/16 |
| `binomial-8` | 0.005 → 0.006 | +2.39% | 2/16 |
| `binomial-14` | 0.262 → 0.269 | +2.48% | 5/16 |
| `binomial-16` | 0.961 → 0.886 | −7.82% | 12/16 |
| `binomial-18` | 3.804 → 1.128 | −70.35% | 16/16 |
| `binomial-20` | 23.309 → 1.727 | −92.59% | 16/16 |
| `three-5` | 0.012 → 0.013 | +1.35% | 7/16 |
| `three-8` | 0.330 → 0.339 | +2.65% | 8/16 |
| `three-10` | 3.054 → 1.009 | −66.96% | 16/16 |
| `three-12` | 37.503 → 2.119 | −94.35% | 16/16 |

## 再測定と反復

初回の [対照 7 本](jit-pairs.txt)（[生値](jit-pairs.csv)）で `collatz` が
+3.29%、`trees` が +2.62%、`fib` が −0.51% だったため、
[全 26 入力](repeat.py)を 48 組に増やして再測定した。
[集計](repeat.txt)（[生値](repeat.csv)）では順に +6.71%、−4.87%、+1.46%。
前の 2 件は再標本化の幅に 0 を含む。`fib` は +0.04〜+4.10% であり、
単項再帰に対する小さな費用の増加を否定できない。
`binomial-14` は 0.311 → 0.341 ms（+9.72%、短縮 1/48 組）、
`binomial-16` は +0.41%（−4.90〜+15.47%）。判定前の短い入力に負担が残る。
`three-8` は +6.88%（−6.97〜+13.14%）。試作時の倍以上の悪化は再現しなかった。
`tak-6` は −49.89%（47/48）、`sum-17` は −89.34%、
`binomial-20` は −93.00%、`three-12` は −94.45%（後者 3 件は 48/48）。
同じ入力でも実時間は実施時点で変動した。異なる測定の絶対時間は直接比較しない。

[提供されたコードの呼び出しを繰り返す場合](../2026-12-29-word-counts/compare.py)は
各プロセスで最初の 5 回を除き、10 回 × 3 プロセスで比較した。
機械の初期化や入力のコンパイルは含まず、表示を含む。
[計測](jit-cli.txt)で `tak` は 1.886 → 0.084 ms（−95.53%）。
[各回の値](compare.csv)の取得時に予熱も含む全実行の答えを確認した。

[システムアロケータでの実行と観測](../2026-12-29-branching-tails/check.rs)を
Memcheck にも通した。`tak-6`、`sum-17`、`binomial-20`、`three-12` を
同じプロセスで順に実行し、報告されたエラーは 0、確実なリークは 0 バイト。
[計時記録](meter.tsv)は初版、第 2 版、最終版、再測定の順で、
観測と Memcheck を含め 244 起動、計時区間の合計は 257.18 秒。

## 再現

`EXAMPLES` は提供された比較用プログラムのディレクトリを絶対パスで指定する。
[末尾の辺の比較](../2026-12-29-branching-tails/README.md)と同じ依存関係を使う。
退避のしきい値を比較した試作 2 版は測定値のみを保存し、ここでは最終版を再現する。

```bash
set -euo pipefail
: "${EXAMPLES:?input folder}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
d=$v/2026-12-29-branch-stack
base=$v/2026-12-29-word-counts
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" cycles stack
cd "$w/current"
ulimit -s 65536
keys=(tak-{3,4,5,6,7} sum-{8,12,14,17,19} binomial-{8,14,16,18,20} three-{5,8,10,12})
mkdir "$w/inputs"
python3 -B "$d/trees.py" --inputs "$w/inputs" "${keys[@]}"
for t in cycles stack; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/cycles.txt" "$w/stack.txt"
bins=("$w/cycles-jit" "$w/stack-jit")
taskset -c 6-8 python3 -B "$d/trees.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$d/trees.py" "$w/jit.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/cycles-jit/yuami" "$w/stack-jit/yuami" tak
taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" fib collatz mandel sieve queens trees state > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 6-8 python3 -B "$d/repeat.py" "${bins[@]}" > "$w/repeat.csv"
python3 -B "$d/repeat.py" "$w/repeat.csv"
bash "$base/link.sh" "$v/2026-12-29-branching-tails/check.rs" "$w/stack-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{tak-6,sum-17,binomial-20,three-12}.yu
```
