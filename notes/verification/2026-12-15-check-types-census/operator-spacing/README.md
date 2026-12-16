# 演算子の空白と並置の引数

2026-12-16。[前回](../reexports/README.md) に続き、`a2284c094` を検査した。

## 再現と修正

`(each 1..20 + each 1..20).list.say` の右辺の引数だけが `1` で終わり、
`..20` が外側に残って `InconsistentTypes` になった。入れ子の構文解析に
`+` の右結合力を持ち込んでいたためである。Y2 固定版の `ExprLedTag::MlNud`
と同様、引数には新しい演算子列を開き、外へ戻るときに元の結合力を使う。
[構文の検査](../../../../crates/yu-syntax/src/tests/operators.rs) は内外の結合力の
大小を入れ替え、コメントのある境界も検査する。

[§1.5](../../../../spec/01-lexical.md) の密着と宣言した結合力を順に比較し、
[実行](../../../../crates/yu-core/tests/script_spacing.rs) と型推論に使う。
`1..2 + 1..2` は二つの範囲が `+` の引数になることを型検査の前に確認した。
範囲の加算の辞書は追加していない。数値の符号を含む前置演算子も同じ結合を使う。
途中版で時刻の計算中の `-9` だけが推論で結合を経由せず、時計の行注釈がある
3 例の検査に失敗した。前置の種類を推論側で再列挙していた分岐を除き、再検査した。

## §6 と照合

[OperatorChains](../../../../lean/Yulang/OperatorChains.lean) の `parse_exact` は
任意の中置列でスタックによる計算と再帰的な結合規則を双方向に結ぶ。
`soundWith` は前置も含む列を解決済みの項に結合してから
`QualifiedExecution.infer` に接続する。[§6 追補](../../../design/2026-12-15-unified-inference.md)
のとおり、密着判定や宣言済み結合力の順位変換は前提で、Rust の一般の対応は未証明。
宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の
4 項目は引き続き未完了。今回消えた項目はない。

[照合器](../../../../tools/census/OperatorChains.lean) は `+` と `*` を 3 箇所に置き、
各演算子の左右の空白を独立に変え、先頭を符号なし、密着した負号、離れた負号に変えた。
[1,536 件](operators.csv) で Lean の結合を整数上で評価した値と CLI の出力が一致した。
ここでは推論したスキームや字句の一致を検査していない。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/OperatorChains.lean "$PWD/../target/release/yulang"
```

Lean は 1,553 件のビルド、Yulang 103,225 宣言と SpecExamples 41 宣言の公理監査、
実行例 13 本が成功した。上記の両定理の公理は propext、Classical.choice、Quot.sound。
`cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
yu-core の全機能・全ターゲットの Clippy（警告を拒否）と
yu-core・yu-playground の全機能テスト 1,492 件が通過した。
`cargo test --locked -p yu-syntax` は 1,746 件が成功し、手動性能計測 1 件は対象外。
構文回復の指紋は変更していない。

Playground の release ビルド、Wasm の 11 例、Chromium の 26 例が成功した。
[元の式と括弧を付けた式](../../../../crates/yu-core/tests/script_methods.rs) は
ネイティブと Wasm の双方で、重複を保った 400 個の和が順序も含め一致した。

## 互換性と時間

[Y2 原文](raw.md) はハーネスの置換を含む。[runtime](raw.csv) は 128 本中
型検査 102、正常終了 91、標準出力一致 72、負例の診断一致 24/28。
examples は 34 本中型検査・正常終了 28、標準出力一致 24。
[現行の examples と playground](../module-paths/current.csv) は 58 本全てで
公開型の省略なしに型検査とネイティブ実行に成功した。

[固定 610 件](outcomes.csv) は成功 291、型検査失敗 303、実行失敗 16。
[319 件の理由と内訳](../reexports/reasons.csv) は前回と同じで、
Unknown 126、InconsistentTypes 57、Syntax 45、Unsupported 41、その他 34。
公開型と判定の差はなく、原文の標準出力の差は時計を使う 3 本だけだった。

Linux の CPU 19 で順番を交替し、初回を除く 3 回の中央値を合計した。
[基準版との比較](timing.csv) は両方で公開型に省略のない 193 件で
`301c0cfdf` 53.881 ms、今回 45.460 ms。[直前の実装との比較](paired.csv) は
307 件で `966fbe322` 139.280 ms、今回 141.013 ms（+1.2%）。
演算子の隣のトークンを調べる処理が増えた。制約数と呼び出し数は同じであり、
この測定から時間差の原因は特定できない。Y2 の保存結果と対応する 260 件では
Y3 の推論 128.60 ms、実行 83.37 ms、Y2 の build_poly 68,210.90 ms、
実行 14,747.76 ms。Y2 と Y3 は計測区間が異なる。
