# SCC 縮約による伝播の保存

2026-12-16。Y3 `89f530acc` の推論器を一時ディレクトリで計測した。
[前回](../cycle/README.md)と同じ固定 610 件の公開型または診断を照合し、全件一致した。
この変更は検査側だけなので、原文の実行と所要時間は同じ実装の前回の値を参照する。

縮約を通った固定入力は `spec/02-declarations__L39.yu` の 1 件。
別に 2、3、5、8、16 関数の相互再帰を 6 種類、宣言順を正逆にして計 60 件生成した。
全ての関数で公開型が得られることを確認した。合計 61 件について
[値と行の各グラフ](graphs.jsonl)を [CSV](projection.csv) と同じ順で保存した。
各行は元の先行頂点リスト、入力のフラグ、各頂点の代表、縮約後の先行頂点リストの順。
122 個全てが Lean の検査に通った。辺の欠落、余分な辺、独立な入力の同一視、
範囲外の代表を作った対照 4 件は全て拒否した。

|対象|元の頂点|入力|代表|
|---|---:|---:|---:|
|値|3830|1098|1680|
|行|1910|204|265|

[検査の定理](../../../../lean/Yulang/SccProjection.lean) は入力の選択を所与とする。
グラフの生成、入力の選択、一般化する変数と出力の対応は監査範囲に含まない。
検査は頂点ごとに探索する。通常のコンパイラに探索も記録も追加しない。

`FIXED` は[計測手順](../../../../tools/census/runs.md)で作った同じ版の固定集合とする。

```sh
(cd lean && lake build Yulang.SccProjection)
export LEAN_PATH="$PWD/lean/.lake/build/lib/lean"
python3 -B tools/census/inference_time/collapse_build.py "$ROOT" --rev 89f530acc
python3 -B tools/census/scc_projection.py "$ROOT/contraction" "$FIXED" "$ROOT/verified"
```
