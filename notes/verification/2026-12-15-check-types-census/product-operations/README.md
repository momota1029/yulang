# 操作の引数と応答に異なる積を使う（2026-12-16）

対象は `b1910258d` の [§6 追補](../../../design/2026-12-15-unified-inference.md)。
変更前は `(int, str) -> (str, (float, int))` の操作が結果側の
`Unsupported(ParenthesizedTypeGroup)` で止まった。変更後は引数と応答の形を
別々に記録し、通常の送信式と継続の両方で応答の形を使う。

## 核と CLI

[照合器](../../../../tools/census/ProductOperations.lean) で入れ子の回数 5 通り、
葉 2 通り、腕から同じ積を返す場合と外側の値を付け足す場合を組み合わせた。
[20 件](products.csv) で核の `compile` と `execute` による結果と release 版の
`run --print-roots` が一致した。CLI の出力を作るために行った変換は整数と積の文字列化。
この照合は型制約の解の存在証明を含まない。debug 版は深さ 8 の入力が構文解析の
深さ制限に達した。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ProductOperations.lean "$PWD/../target/release/yulang"
```

Lean のビルド、実行例 13 本、公理監査（Yulang 104,240 宣言、SpecExamples 41 宣言）が成功。
`ProductPackets.sound` の依存は `propext`、`Classical.choice`、`Quot.sound`。
`dispatch_exact` は生成した二関数の評価結果を前提とする計算木の等式で、
`sound` は元の環境の対応から追加した関数の型を導く。
§6 の未対応は宣言の解決、一般の role 辞書、一般の payload、Rust の伝播と
スキームの対応の 4 項目。今回の拡張で一般の payload のうち実行中に作った
二項の積を送受信できるようになった。項目全体の完了はない。

## 回帰

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
`cargo clippy -p yu-core --locked --all-features --no-deps --tests -- -D warnings`、
`cargo test --locked --all-features -p yu-core -p yu-playground`（1,514 件）、
census の Python テスト 8 件が成功。依存先を含む Clippy は
`chasa-recover` に既存の警告が 5 件あり、警告をエラー扱いにすると失敗する。

[Y2 原文](raw.md) は runtime 128 件中、型検査 102、正常終了 91、標準出力一致 72、
負例の診断一致 24/28。examples 34 件中、型検査と正常終了 29、標準出力一致 25。
[原文の各行](raw.csv) と [現行例 58 件](current.csv) の型検査は全文表示。
現行例は全て正常終了し、公開型の欠落はなかった。
同じ release 版で 256 層の `group` を確認し、`--types` の出力は改行込み 61 文字で
`...` と全文表示の案内があり、`--types-full` は改行込み 3,344 文字で期待した型と完全一致した。

[固定 610 件](outcomes.csv) の合否、型検査の原因、公開型は直前と一致した。
成功 293、型検査失敗 301（Unknown 126、InconsistentTypes 57、Syntax 45、
Unsupported 39、その他 34）、実行失敗 16。[317 件の理由](../list-view/reasons.csv) は変わらない。
原文の実行出力が直前と異なるのは時計を使う 3 件。

CPU 19 で入力ごとの中央値を合計した。[直前の Rust 版](paired.csv) `c352b66c2` から
今回の推論時間は型検査成功 309 件で 159.888 → 159.920 ms、拒否 301 件で
69.056 → 69.442 ms。[基準版](timing.csv) `301c0cfdf` と共通で型検査に通る 193 件では
53.637 → 47.087 ms。保存値と照合できる 262 件は Y3 の推論 137.437 ms、実行 84.488 ms。
Y2 の build_poly は 73,717.900 ms、実行は 14,750.864 ms。計測区間は異なる。
