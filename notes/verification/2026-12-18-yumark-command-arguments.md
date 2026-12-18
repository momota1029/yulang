# Yumark のコマンドに続く引数列の検査

2026-12-18。[引数列の仕様](../../spec/yumark.md#コマンドの引数列確定実行用の文書)と
[実装と核の範囲](../design/yumark-typesetting.md#前置後置コマンドの引数列2026-12-18)を参照。

## 構文と実行

```sh
cargo test -p yu-syntax --locked --test quoted_documents -- --test-threads=2
cargo test -p yu-syntax --locked --lib -- yumark doc_comment --test-threads=2
cargo test -p yu-core --locked --features syntax --lib -- 'syntax::yumark::' 'syntax::script::document::' 'syntax::script::manuscript::' 'syntax::script::rows::incremental' --test-threads=2
cargo test -p yu-core --locked --features syntax --test script_apply --test script_docs --test script_blocks --test script_rows --test script_incremental --test script_surface --test yumark_chapters -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
```

選択したテストは順に 21、96、39、865 件成功。計測用の 12 件は無効のまま。
整形、依存グラフ、ワークスペースの検査も成功した。

- 前置と後置について、波括弧の前後の空白とタブ、改行一つ、空行での終了を LF と CRLF で検査した。
  空白に続く波括弧を受け取る決定に合わせ、従来の `\f {本文}` の期待値をブロック一つに変更した。
  768 個の引数が同じ親の下に並び、外の引用の閉じ括弧が残ることも調べた。
- `\f()[題]`、二組の空の丸括弧、既定引数、空の文書、後置の左辺を実行結果で検査した。
  描画しない文書の操作は起きず、二度描画すると二度起きる。未定義名の診断は改行を挟んでも原文の位置を指す。
- `\wrap{本文}` の次の行の `前[次]:view` を ` [次]:view` に変えると、一括解析では呼び出しが
  二つから一つに減る。修正前の一字句更新は二つのままだった。修正後は範囲指定でも全文の差し替えでも
  この場合に再解析し、`前` を `字` に変えるだけなら一字句更新の結果が一括解析と一致した。

引数列の走査は隣り合う引数ごとに繰り返す。次の引数がない場合、先読みした空白を本文側でも読む。
兄弟の引数の数に応じて再帰の深さは増えない。速度の比較は行っていない。

## 論文と核

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/yumark_article_chapters.py "${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

`\contents(page_number_sample="888")()` と `\contents(page_number_sample="888", ())` は
ともに `\outline("888")` と同一の PDF バイト列になった。
[三章の論文](2026-12-18-yumark-article-contents.md#目次と章)の数式変更と節の挿入でも
差分実行の HTML、PDF、位置表が一括実行と一致した。

Lean のビルド、公理監査と [Lean CI](../../.github/workflows/lean.yml) の実行例 24 本が成功した。
`CommandArguments.order` の依存公理は `propext`、`unit_boundary` はなし。
対象は引数の順序と空の丸括弧による区切りであり、Rust の実装との対応は未証明である。
