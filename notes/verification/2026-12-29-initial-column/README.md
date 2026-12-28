# 遅延列の 1 回目の代入後に機械語へ移る

[計画](plan.md)。[配列を使う機械語](../2026-12-29-native-indexed-loops/README.md)
の準備ができていても、遅延した整数列には最初の代入まで配列の先頭アドレスがない。
書き込み先にこの列があり、反復が 2 件以上残る場合だけ、最初の 1 件を通常の命令で
実行する。成功したら次の添字と残りの件数で列の表を用意する。
機械語も通常の処理も、保存済みのスカラー変数とプリミティブの呼び出し数を引き継ぐ。
未確定の反復の代入を先取りせず、確定後の 1 件を繰り返さない。

[Prefix.lean](Prefix.lean) は
[RegisterLoops.resume](../../../lean/Yulang/RegisterLoops.lean) に対して
最初の反復と残りの接頭部で異なる実装を許す。両方に各反復の正しさの仮定がある。
Lean 4.35.0、`--trust=0`、成功の補題は公理なし、失敗時は `propext` のみ。
[回帰](../../../crates/yu-core/tests/cps_runtime/local_loops/long.rs)は
先頭が 7 の範囲で 35,000 件の演算回数、既存の読み手、先頭からの中断、
書き込みのない分岐を検査する。定数の `map` で始めた当初のテストは実体を持つ列だった。
明示的な範囲の展開に替えて機械語の件数を分けて検査した。

## 結果

[全標本](first.csv)、[分布と対の差](first.txt)。列の初期化と代入、機械語の生成は計時内。
読み手の準備と出力の全件照合は計時外。WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、release、`syntax,pdf,jit`。ABBA または BAAB の 2 回の平均を使い、
予熱 2 組後、順序を半々にした 24 組。単位は ms。[計時](meter.tsv)は 13 起動、29.96 秒。
比較は[直前の機械語版](../2026-12-29-native-indexed-loops/README.md)を基にし、
通常の比較命令をまとめる別実験は含めていない。

| 処理 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 遅延列の更新 | 32,768 | 0.702 | 0.367 | −47.72% | 24/24 |
| 遅延列の更新 | 131,072 | 1.491 | 0.529 | −64.52% | 24/24 |
| 実体を持つ列の更新 | 131,072 | 0.891 | 0.919 | +3.12% | 13/24 |
| 先頭だけ書き込まない | 131,072 | 2.226 | 2.271 | +2.05% | 11/24 |
| 添字の並べ替え | 65,536 | 16.908 | 13.329 | −21.17% | 22/24 |
| 平均順位 | 65,536 | 41.038 | 38.228 | −6.85% | 18/24 |

[更新の変更前](buffers-counters.txt)、[更新と並べ替えの変更後](first-counters.txt)。
遅延列の更新は 131,071 回、マージは計 1,048,576 回中 983,039 回が機械語で実行された。
実体を持つ列や最初の書き込みを見送る場合の時間差は明確でない。
最初の反復後も遅延列が残れば、以降は通常の処理を続ける。
計算量は更新で O(n)、マージで O(n log n) のまま。

Memcheck 3.26.0 の `--leak-check=full` で遅延列の更新 32,768 件、
[長さの変更](../2026-12-29-native-indexed-loops/lazy.yu)、添字の並べ替え 65,536 件を
続けて実行し、機械語の回数と出力を再確認した。エラー 0 件、確実・間接の喪失は
0 バイト、喪失の可能性ありは 522 ブロック、52,343 バイト。同じ検査で先行 2 版の
[入力](../2026-12-29-native-indexed-loops/README.md)にも同じ分類と件数が出た。

## 再現

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-initial-column
s=$v/2026-12-29-stable-order
m=$v/2026-12-29-native-indexed-loops
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$m/build.sh" "$w" buffers first
cd "$w/joint"
ulimit -s 65536
args=(deferred-32768 deferred-131072 packed-131072 skipped-131072)
mkdir "$w/inputs" "$w/n"
python3 -B "$d/measure.py" --inputs "$w/inputs" "${args[@]}"
python3 -B "$s/ordering.py" --inputs "$w/n" 65536 arg arrange center positions
for name in buffers first; do
    bash "$s/counters.sh" "$w/$name-counter" "$w/$name-jit" "$w/inputs/"*.yu "$w/n/"*.yu "$m/"{current,lazy}.yu
done
taskset -c 6-8 nice -n9 python3 -B "$d/measure.py" "$w/buffers-jit" "$w/first-jit" "${args[@]}" arg-65536 positions-65536 > "$w/result.csv"
python3 -B "$d/measure.py" "$w/result.csv"
export YUAMI_CACHE=off YULANG_CACHE=off
valgrind --tool=memcheck --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 \
    "$w/first-counter" "$w/inputs/deferred-32768.yu" "$m/lazy.yu" "$w/n/arg.yu"
```
