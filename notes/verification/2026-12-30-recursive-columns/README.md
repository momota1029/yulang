# 一列の中で同じ整数の答えを参照する

[4,096 回を一つずつ実行したとき](../2026-12-30-linear-comparison/README.md)に
呼び出しの準備に時間を使っていたため、閉じた一引数の整数の二分岐について、
引数以外の条件を一度だけ読む。`map` と整数の `fold` が対象。
長さは 128 以上 2^22 以下。定数のほか入力列からの添字読み出しは、
列が確定し範囲内に収まる場合だけ使う。呼び出しごとの深さを検査し、
観測中やデバッグ中、整数の範囲を外れる場合は元の実行に任せる。

上位ビットを含む引数そのものと結果を 64 組まで保存する。同じ枠で衝突したら
対ごと入れ替える。一巡する間に失敗した場合は途中の結果を公開しない。
表の初期化は一定、参照は各要素 1 回、合計自体の順序を変えない。
異なるキーが同じ枠を交互に使うと再計算の削減はない。

[IntegerColumn.lean](IntegerColumn.lean)では、一引数の評価を固定した部分関数とし、
`replace`、`entry`、`ordered`、`vacant` を `--trust=0`、警告エラー化で確認した。
`#print axioms` に現れる公理は `propext`。結果が得られたときの順序付きの
畳み込みとの一致が対象。命令の認識と呼び出しの課金は前提に含まれる。

[同一組の 50 件の中央値と範囲](../2026-12-30-linear-comparison/columns/table.md)で
`tree` の 2.5660 → 0.0171 ms に対し、対象外の `loop` は 2.0819 → 2.1333 ms。
[入力と期待値](cases) 8 件を通常実行と観測で確認した。
[Memcheck](memory.txt) は無効なアクセス、確定・間接リークが 0 件、
`possibly lost` は 51,113 バイト残った。[検査の台帳](meter.tsv) は 1 起動、5.82 秒。
同じ出力に対して処理の選択、深さ不足、負数や衝突も Rust の単体テストで確認した。

## 再現

[速度比較](../2026-12-30-linear-comparison/replay.sh)の `fresh` と `lookup` で
計時を再現できる。以下は出力とメモリの検査。オフライン用の Rust 依存物と
Valgrind を使う。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-recursive-columns
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && lake env lean --trust=0 -DwarningAsError=true "$d/IntegerColumn.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" fold
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-29-branching-tails/check.rs" "$w/fold-jit" "$w/check"
ulimit -s 65536
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$d/cases/"*.yu
```
