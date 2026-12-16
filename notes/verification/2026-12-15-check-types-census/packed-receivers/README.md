# 深い公開型の保持と CLI の省略表示（2026-12-16）

`c352b66c2` の [§6 追補](../../../design/2026-12-15-unified-inference.md) と
[§7.4](../../../../spec/07-display.md) を検査した。

## 型を保持できた範囲

[照合器](../../../../tools/census/ClosedReceivers.lean) は平衡木、左右が同じ部分を
共有する木、左または右に深い木に、自由な引数を左右それぞれに加える。
同じ関数を葉と二要素の組で具体化する。Lean で閉じた部分を構成子列から開き直し、
元の項への代入と比較した。一般化した型と二つの使用時の型について、
[32 件](receivers.csv) 全てで CLI の全文と一致した。

```sh
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ClosedReceivers.lean "$PWD/../target/release/yulang"
```

[文書の生成器](../cycle/yumark/scale.py) の `chain-infer` で [8 サイズ](chain.csv) を調べた。
`old_chars` は `adbe0d553` の公開型を取得できた文字数で、`doc: …` は 0 と数えた。
`check --types-full` の結果は `() -> `、葉数より一つ少ない `group(` の列、`leaf`、
同数の `, leaf)` の列と一字ずつ照合した。4,096 葉で 53,245 文字。
通常の `check --types` では 600 文字を超えた場合だけ略し、標準エラーに
全文表示の案内を出す。各サイズで `run --print-roots` の HTML と Markdown の
結果も全ての葉について照合した。引数の共有により型の木が巨大になる場合の
訪問数の上限、一般の開いた型の深さ制限、循環し得る行引数の表示上限は残る。

## 回帰と監査

fmt、check-graph、workspace check、yu-core の Clippy、yu-core と yu-playground の
全機能テスト 1,510 件、census の Python テスト 8 件が成功した。
Lean はビルド、公理監査（Yulang 103,974 宣言、SpecExamples 41 宣言）、CI 実行例 13 本が成功した。
`Packed.sound` の依存は `propext`、`Classical.choice`、`Quot.sound`。
§6 の残る項目は宣言の解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応。
今回は受け手の表現を検査した。これらの未対応項目の完了はない。

[Y2 原文](raw.md) は runtime 128 件中、型検査 102、正常終了 91、標準出力一致 72、
負例の診断一致 24/28。examples 34 件中、型検査と正常終了 29、標準出力一致 25。
[原文の各行](raw.csv) と [現行例 58 件](current.csv) の検査は全文表示を使った。
現行例は全て正常終了し、公開型の欠落はなかった。

[固定 610 件](outcomes.csv) の型検査の合否、原因、公開型は直前と一致した。
成功 293、型検査失敗 301（Unknown 126、InconsistentTypes 57、Syntax 45、
Unsupported 39、その他 34）、実行失敗 16。[317 件の理由](../list-view/reasons.csv) は変わらない。
原文の出力が直前と異なるのは時計を使う 3 件。

CPU 19 で各入力の中央値を合計した。[直前の Rust 版](paired.csv) `59b57249d` と
今回の推論時間は型検査成功 309 件で 149.536 → 149.557 ms、拒否 301 件で
65.491 → 67.257 ms。[基準版](timing.csv) `301c0cfdf` と共通で型検査に通る 193 件では
52.034 → 45.412 ms。保存値と照合できる 262 件は Y3 の推論 134.121 ms、実行 85.353 ms。
Y2 の build_poly は 73,717.900 ms、実行は 14,750.864 ms。計測区間は異なる。
