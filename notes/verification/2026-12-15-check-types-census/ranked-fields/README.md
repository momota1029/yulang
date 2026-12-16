# 構造体の関数 field の全称量化

2026-12-16。[前回](../operator-spacing/README.md) に続き `70fd626c1` を検査した。

## §4.6 と §6

修正前は `struct poly {call:'a -> 'a}` に恒等関数を格納すると
`Unsupported(TypeExpression)` になった。一方、`int -> 'a` に常に 1 を返す
関数を格納して呼べた。[回帰テスト](../../../../crates/yu-core/tests/script_ranked_fields.rs)
でこの両方向と、未使用の構築、外側の変数の共有、局所の別名、行の転送、
通常の構造体での `ref.run` に相当する署名を検査した。
関数 field の戻り行の省略は[§4.6](../../../../spec/04-types.md) に従い純粋とした。

[RankedFields.sound](../../../../lean/Yulang/RankedFields.lean) は
解決済みの一つの field と任意個の別名について、構築を一度だけ評価し、
再開の後も同じ値を全ての具体化で使えることを §6 の `SafePrefix` に接続した。
[設計上の前提](../../../design/2026-12-15-unified-inference.md) は宣言解決済みの入力と
固定した実行時レイアウト。構造体全体の実装や全称制約の判定器までの証明は残る。
宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応の
4 項目は引き続き未完了。今回消えた項目はない。

[照合器](../../../../tools/census/RankedFields.lean) は `RankedFields.fixed` が
生成した存在制約から、二引数の一方を返す関数の入力と出力、
および callback の行と出力行の束縛先を読む。この断片での同じ変数への参照と
CLI の受理・拒否を比較し、受理する二引数関数の実行結果も照合した。
[36 件](fields.csv) で一致し、受理と拒否が各 18 件。
一般の制約求解やスキーム全体の同値性はこの検査の範囲外である。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cargo test --locked -p yu-core --all-features --test script_ranked_fields
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/RankedFields.lean "$PWD/../target/release/yulang"
```

Lean は 1,554 件のビルド、Yulang 103,410 宣言と SpecExamples 41 宣言の公理監査、
実行例 13 本が成功した。`RankedFields.sound` の公理は propext、Classical.choice、Quot.sound。
Rust は整形、xtask check-graph、workspace の check、yu-core の全機能・全ターゲットの
Clippy（警告を拒否）、yu-core・yu-playground の全機能テスト 1,498 件が成功した。
Playground の release ビルド、Wasm 11 例、Chromium 26 例も成功した。
追加で Wasm 上で多相 field の正常例 4 件と負例 6 件を確認した。
可変変数に関数 field を持つ構造体を束縛する `my $p = poly {call: \x -> x}`
は `Unsupported(IdentifierPattern)` となり、可変参照経由の書き換えは未検証である。

## 互換性と時間

[Y2 原文](raw.md) は Y2 ハーネスの置換を含む。[runtime](raw.csv) は 128 本中
型検査 102、正常終了 91、標準出力一致 72、負例の診断一致 24/28。
examples は 34 本中型検査・正常終了 28、標準出力一致 24。
[現行の examples と playground](../module-paths/current.csv) は 58 本全てで
公開型の省略なしに型検査とネイティブ実行に成功した。

[固定 610 件](outcomes.csv) は成功 291、型検査失敗 303、実行失敗 16。
[319 件の理由](../reexports/reasons.csv) と型検査失敗の内訳は前回と同じで、
Unknown 126、InconsistentTypes 57、Syntax 45、Unsupported 41、その他 34。
公開型と成否に差はなく、原文の標準出力の差は時計を使う 3 本だけだった。

Linux の CPU 19 で順番を交替し、初回を除く 3 回の中央値を合計した。
[基準版との比較](timing.csv) は両方で公開型に省略のない 193 件で
`301c0cfdf` 50.185 ms、今回 43.024 ms。[直前の実装との比較](paired.csv) は
307 件で `a2284c094` 143.829 ms、今回 141.761 ms（−1.4%）。
個別に遅くなる例があり、この差だけでは高速化と判断できない。
Y2 の保存結果と対応する 260 件では Y3 の推論 123.51 ms、実行 82.80 ms、
Y2 の build_poly 68,210.90 ms、実行 14,747.76 ms。Y2 と Y3 は計測区間が異なる。
