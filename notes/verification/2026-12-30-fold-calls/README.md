# 固定引数を伴う末尾呼び出し

[二分岐の列](../2026-12-30-recursive-columns/README.md)の比較で、
`loop` だけに呼び出しの費用が残った。64 ビット JIT 版で 1,024 件以上あり、
一引数関数が閉じた末尾呼び出しを行う場合、入力ごとの引数を差し替える。
対象はその入力と整数定数だけを渡す通常の辺。子の引数の個数、課金と
次の呼び出し元を検査する。最適化の中断時には私有の引数と表を捨てる。
引数の可変部分が複数箇所でも、全てに同じ入力を書く。

[Projection.lean](Projection.lean)の `refresh` は、前回の引数を入力位置だけ
差し替えた結果と、全ての引数を作り直した結果の一致を示す。
`--trust=0` と警告エラー化で確認し、公理依存なし。成功時に作業用の領域から
引数に書き戻さないことと、失敗時に再利用しないことは Rust 側の前提。
JIT コードや関数認識の正しさまでは扱わない。

[同一組の計時](../2026-12-30-linear-comparison/both/table.md)では `loop` が
3.2305 → 0.0209 ms、対照の `tree` は 0.0257 → 0.0234 ms。
[各言語に同じ表を設けた比較](../2026-12-30-lookup-comparison/both/table.md)
では同じ `loop` が 0.0272 ms、Rust 0.0040 ms、OCaml 0.0110 ms。
この開きを次の [入力の扱い](../2026-12-30-integer-inputs/plan.md) で調べた。

[出力検査](cases)は短い列、整数定数の引数、入力の再利用、途中の桁あふれなど
8 件で通常と観測の双方が一致。[Memcheck](memory.txt) は無効なアクセスと
確定・間接リークが 0 件、`possibly lost` が 51,113 バイト。
[固有の台帳](meter.tsv) は 1 起動、8.82 秒。

## 再現

[速度比較](../2026-12-30-linear-comparison/replay.sh)の `fresh` と `lookup` で
計時を再現できる。以下は出力とメモリの検査。オフライン用の Rust 依存物と
Valgrind を使う。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-fold-calls
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && lake env lean --trust=0 -DwarningAsError=true "$d/Projection.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" branch
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-29-branching-tails/check.rs" "$w/branch-jit" "$w/check"
ulimit -s 65536
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$d/cases/"*.yu
```
