# 列の範囲と演算を一度だけ選ぶ

[計画](plan.md)に沿い、整数列、両端キューのビュー、範囲を一度だけ分類した。
末端や上限を事前に検査し、混在する列は各要素の整数性も検査する。
特に `VecDeque` の途中から物理配置の境界をまたぐ場合と、
`i64::MAX` で終了する範囲を Rust の単体テストに含めた。
畳み込みでは演算と引き算の向きも事前に選ぶ。結果の結合は元の順に行う。

64 枠の表は、先頭だけキーを 1、それ以外を 0 で初期化した。
0 の位置は 0、1 の位置は 1 なので、未使用の枠はどの入力にも一致しない。
[EmptyKeys.lean](EmptyKeys.lean)の `mismatch` と `start` で、
[表の条件](../2026-12-30-recursive-columns/IntegerColumn.lean)が成立することを
`--trust=0`、警告エラー化で検査した。公理は `propext`。
Rust の 64 ビット演算そのものと、入力の範囲の判定はこの補題の外にある。

[全言語で表を使う場合](../2026-12-30-lookup-comparison/inputs/table.md)は
4,096 件で `tree` が 29.7 → 7.9 µs、`loop` が 30.4 → 7.8 µs。
同じ組で C 4.0、Rust 4.6、OCaml 16.0、Node 38.7 µs。
[他言語で毎回計算する場合](../2026-12-30-linear-comparison/inputs/table.md)
では `tree` が 25.1 → 8.2 µs、`loop` が 25.5 → 6.8 µs。
重複の多い入力で、表が使えない一般の列の結果は含まない。

[二分岐](../2026-12-30-recursive-columns/cases)と
[末尾](../2026-12-30-fold-calls/cases)計 16 件の出力を通常と観測で検査。
[Memcheck](memory.txt) は無効なアクセスと確定・間接リークが 0 件。
`possibly lost` は 51,113 バイト残った。[検査](meter.tsv) は 1 起動、25.39 秒。

## 再現

[速度比較](../2026-12-30-linear-comparison/replay.sh)の `fresh` と `lookup` で
計時を再現できる。以下は出力とメモリの検査。オフライン用の Rust 依存物と
Valgrind を使う。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-integer-inputs
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
e=$v/2026-12-30-recursive-columns
(cd lean && lake env lean --trust=0 -DwarningAsError=true -R "$e" -o "$w/IntegerColumn.olean" "$e/IntegerColumn.lean" &&
  LEAN_PATH="$w" lake env lean --trust=0 -DwarningAsError=true "$d/EmptyKeys.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" input
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-29-branching-tails/check.rs" "$w/input-jit" "$w/check"
ulimit -s 65536
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$v/2026-12-30-recursive-columns/cases/"*.yu "$v/2026-12-30-fold-calls/cases/"*.yu
```
