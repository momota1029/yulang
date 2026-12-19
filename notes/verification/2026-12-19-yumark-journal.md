# 二段組み、紙面編集、LaTeX の検査

2026-12-19。公開用の例で行える検査を記す。研究原稿や移植用の入力、
その内容に依存する測定値と生成物はローカルの作業領域にだけ保存する。

## 本文と図表の位置

[測量の例](../../examples/yumark_journal/README.md)の本文幅は左右各 200 pt、
段間は 20 pt。図の幅は 380 pt であり、通常の段には収まらない。
PDF の位置情報と本文の抽出結果を独立に調べる。図の前の脚注は元の段に残す。
左右の分割位置は、後続の図表と脚注が同じページに収まる範囲で高さの差を小さくする。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf --bin yulang
cargo test -p yu-core --features syntax,pdf --lib typeset::pdf:: -- --include-ignored
cargo test -p yu-core --features syntax,pdf --example math_pdf latex::
python3 tools/census/yumark_spanning.py target/release/examples/math_pdf
python3 tools/census/yumark_latex.py target/release/yulang
```

標準の数式書体と本文書体は `YUMARK_FONTS` で設定できる。
Python の `pypdf`、pdfLaTeX、XeLaTeX と pdftotext を使用する。

- 表題と本体が離れないこと、全幅の後で二段に戻ること、次ページに送った図への
  リンクが追従することを検査する。段幅に入らない図表と全幅を超える図では診断を確認する。
- 同じ原稿の観測値を替え、図と集計値を検査する。失敗後も直前の PDF を保ち、
  原稿を元に戻すと位置情報が元に戻ることを確認する。
- [LaTeX の例](../../examples/yumark_latex/README.md)は書き出したソースを単独で組む。
  ここで確認するのは参照、図表、本文の引き継ぎである。
  版面を比較する場合には別に LuaLaTeX 版の用紙、段幅、本文の高さ、行送り、書体を合わせる。
  見出しの高さ、長い数式を折る位置、挿入物の移動方法はそれぞれ記録する。

## 紙面上の編集

```sh
npm ci --prefix web/playground
sh web/playground/scripts/build-preview.sh
export CHROMIUM=/path/to/chromium
node web/playground/scripts/check-paper-edit.mjs "$PWD/target/yumark-preview.html"
node web/playground/scripts/check-paper-edit.mjs "$PWD/target/yumark-preview"
node web/playground/scripts/check-preview.mjs "file://$PWD/target/yumark-preview.html"
```

紙面編集は初期状態ではオフ。「紙面編集」をオンにし、文字、行内の式、行内のコマンドを
クリックする。文字は原稿の対応位置を選ぶ。式やコマンドはその場で原稿表記に変わり、
前後の本文も組み直す。カーソルを外すか Esc を押すと通常の表示に戻る。
標準の表題・著者などで地の文だけを含む行、ラベルのない別行式も扱う。
番号やラベルを付けた別行式、引用を伴う命令、章や独自のブロックは原稿欄から編集する。

原稿欄が入力と取り消しの履歴を持つ。表示用の原稿は別セッションで実行するため、
展開中は通常のプレビューより処理が増える。任意の関数の内部作用までは判別できない。
表示用の文字列を保存、下書き、PDF 出力に使わない。検査は実際の Chromium で
IME 入力、取り消し、改行位置、診断からの復帰、保存と PDF の同一性を確認する。

## 手元の長文を測る場合

```sh
cargo test -p yu-core --features syntax,pdf --test script_incremental manuscript_edits
node web/playground/scripts/check-journal.mjs "$PWD/target/yumark-preview.html" \
    "$PAPER" --lang ja --edits "$EDITS"
```

`PAPER` は単一の .yu 原稿。`EDITS` は本文、数式、作図のパラメータに対する置換を
`{"body":["変更前","変更後"],"math":["x+1","x+2"],"figure":["width=60","width=70"]}`
のように記した JSON ファイル。最初の文字列が一度だけ出る組を選ぶ。
`--lang en` で英語側を選べる。引数に原稿の本文を渡さず、ログには時間と検査項目だけを残す。

初期表示後に一括組版で変更前後のページを採取し、編集と取り消しを一組予熱してから三組測る。
入力から再描画までの時間、コンパイル、実行、組版を分け、中央値と範囲を記録する。
全ページの描画命令、原稿位置、PDF を一括組版と照合する。PDF 書き出し時間は
編集時間に含めない。紙面上の原稿表記の展開時間はこの測定の対象外である。

入れ子の文書引数は外側の実行計画に従い、その内部で再帰的に比較する。
手前の文字数だけが変わった場合はソース位置を更新できる。
同じ呼び出しに複数の文書引数がある場合は従来どおり位置を含めて比較する。
この変更は実行用入力の再構築に限り、型規則や核の評価規則を変更しない。
