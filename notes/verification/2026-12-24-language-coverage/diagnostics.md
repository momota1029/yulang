# コンパイラが受理できない式の案内

2026-12-24。構文の分類と UTF-8 のバイト範囲を維持し、コンパイルが失敗したときに
CLI・エディター・Playground で同じ案内を作る。計算や辞書選択の規則、Lean の
評価関係には変更がない。構文の分類だけから理由を断定できない場合は確認箇所を示す。

```yulang
struct point {x:int,y:int}
my p = point {x:1,y:2}
say p
```

この例は `54..55: Unsupported(FieldTail)`。呼び出した引数 `p` に印を付け、
`point` に `Display` の実装が見つからないことを示す。未使用の関数に
`pub f (x:point) = x.show` と書いても、既知の受け手に対する同じ検査で
`.show` に印を付ける。次を構造体宣言の直後に加えると `1` が出る。

```yulang
impl Display point:
    pub p.show = "%{p.x}"
```

## 再検査

- `cargo test --locked -p yu-core --features syntax --test cli_input --test editor --test editor_members`
  で 36 件成功。呼び出しと未使用の関数の検査、修正した入力、文字列への案内の区別を含む。
- `cargo test --locked -p yu-playground --lib` で 12 件成功。失敗した実行結果に
  `error.hint` があり、修正後の実行に前の案内が残らないことを確認する。
- `web/playground` の `npm run build` と `npm test` が Wasm の編集による再検査と
  初めからの検査の一致、日本語と絵文字に続くバイト範囲、ブラウザーでの表示を検査する。

## ブラウザーの検査で更新した二つの基準

`npm run build` と Chromium 159 による `npm test` を実行した。Wasm の例 11 件、
ブラウザーの例 27 件およびモード切り替え・編集・PDF 出力の検査が成功した。
先に次の二つの古い期待値を検出した。どちらも配布する補完処理や組版処理には変更を加えていない。

- [Yumark の AMS 原稿](../../../spec/yumark.md) には `proof_heading` が加わった
  （`650d6a1ae3`）。親で定理モジュールを開いた章に `\proo` と入力したとき、
  `proof` と `proof_heading` がこの順で並び、Enter で前者に戻ることを検査する。
- [12 月 20 日の計測](../2026-12-20-ams-article.md) 当時の 3 ページから、
  現行の英語論文の例ではレター判 2 ページになっている。現在の `write_article` は
  `amsart {}` を呼ぶ。診断の変更前の `83fb70564f` の `math_pdf --flow` に
  `tools/census/yumark_article_chapters.py` の `fonts()` を渡し、
  `YUMARK_FONTS` に Playground の `dist/yumark` を指定した。ブラウザーから
  得た PDF と全バイトが一致した（48,719 バイト、末尾の文献 2 件を含む）。
  手元で追加の 9 pt 書体も与えた場合は PDF のバイト列が変わる。ページ数と
  `pdftotext` が返す本文は同じだった。
