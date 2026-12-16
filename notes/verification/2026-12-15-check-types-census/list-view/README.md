# リストの二分と Yumark の再帰走査

2026-12-16。[前回](../ranked-fields/README.md) から `fa0766d2b` までを検査した。
時間は実装の `e85eaa41f` で計測した。続く修正で標準の初期化をテストと共有し、
カスタム prelude の場合は明示的な読み込み時に宣言を登録するようにした。

## 原文と固定集合

[Y2 原文](raw.md) は Y2 ハーネスの置換を含む。[全 162 件](raw.csv) のうち
runtime は型検査 102/128、正常終了 91/128、標準出力一致 72/128、負例の診断一致 24/28。
examples は型検査・正常終了が 28 から 29/34、標準出力一致が 24 から 25/34 になった。
`yumark_value_model_poc.yu` の `where` を維持して調べると、停止の原因は
`join_parts` と `render_children` の `std::data::list::view_raw` が未実装だったことにあった。
原文の HTML と Markdown の走査ではそれぞれ二つの注入を順に実行し、
Y2 の標準出力と 387 バイト全てが一致した。ほかの出力差は時計を使う 3 本だけだった。
未実行の 5 本は辞書の戻り行の仕様差（§6.1）が 4 本と、文書の引用式が 1 本。

[現行例](../module-paths/current.csv) は 58 件とも公開型の省略なしで型検査・実行に成功した。
[固定集合](outcomes.csv) は 610 件中 293 件成功、型検査失敗 301 件、実行失敗 16 件。
型検査失敗の内訳は Unknown 126、InconsistentTypes 57、Syntax 45、Unsupported 39、その他 34。
[残り 317 件の理由](reasons.csv) は前回の一覧から原文とコメント除去版の 2 行を削除した。
既存の公開型と診断には差がなかった。

## §6 と照合

[ListView.sound](../../../../lean/Yulang/ListView.lean) は解決済みのリストの構築と
再帰走査を扱う。左右の再帰計算を共有する腕を含めて任意の深さの `SafePrefix` を導いた。
各腕の推論成功と具体化は `Checked` に明記している。[設計](../../../design/2026-12-15-unified-inference.md)
に記したとおり、左右の部分列を任意の関数に渡す場合と VM の対応は未証明である。
宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の 4 項目は残る。

[照合器](../../../../tools/census/ListView.lean) は `fold` が計算した括弧付きの木と
CLI の実行結果を照合した。長さ 0 から 16 までで、リストの構築方法と左右の呼び出し順を
それぞれ 2 通りに変えた [68 件](views.csv) がすべて一致した。要素列だけでは検出できない
分割位置の違いも検出できる。[Rust 回帰](../../../../crates/yu-core/tests/script_list_view.rs)
では同名の型、型変数の共有、網羅性、複数列の値、開始位置が 0 でない再帰型の区間も扱った。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cargo test --locked -p yu-core --all-features --test script_list_view
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ListView.lean "$PWD/../target/release/yulang"
```

Lean のビルド 1,555 件、Yulang 103,536 宣言と SpecExamples 41 宣言の公理監査、
実行例 13 本が成功した。`ListView.sound` の公理は propext、Classical.choice、Quot.sound。
Rust は整形、依存グラフ、workspace の check、yu-core 全機能・全ターゲットの Clippy（警告を拒否）、
yu-core と yu-playground の全機能テスト 1,503 件が成功した。
Playground の release ビルド、Wasm 11 例、Chromium 26 例と、追加の Wasm 実行
（Yumark 原文、再帰する enum、表示、奇数長の分割）が成功した。

## 時間

Linux の CPU 19 で順序を交替し、初回を除く 3 回の中央値を合計した。
[基準版との比較](timing.csv) は両方で公開型に省略のない 193 件で
`301c0cfdf` 59.333 ms、今回 53.374 ms。[直前の実装との比較](paired.csv) は
307 件で `70fd626c1` 184.443 ms、今回 180.866 ms。ビルドと並行した計測であり、
差を高速化の根拠にはしない。Y2 の保存結果と対応する 262 件では Y3 の推論
153.43 ms、実行 88.93 ms、Y2 の build_poly 73,717.90 ms、実行 14,750.86 ms。
Y2 と Y3 は計測区間が異なる。
