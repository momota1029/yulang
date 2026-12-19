# 書誌データを使う原稿

[本文](main.yu)に文献を挙げる順と、[BibTeX](refs.bib) の登録順を逆にしてある。
本文の最初の引用が [1] になり、同じ文献を再び引用しても番号は変わらない。
末尾の `\bibliography("refs.bib")` のファイル名を `refs.toml` に変えると、
[同じ文献の TOML 版](refs.toml) を使える。ファイル名は親原稿の場所が基準になる。

## 表示を変える

`write_article` の前に次の定義を追加し、末尾を `\bibliography(articles)` に置き換える。

```yu
my short {authors, title = "無題", year = "年不詳"} =
    (authors.join "・") + "「" + title + "」" + year
my articles = references short "refs.bib"
```

書式関数は一件分のレコードを受け取り、本文と同じ書体で出す一行の文字列を返す。
`key` と `kind` は文字列、`authors` は文字列のリスト。TOML では表名がキーで、
種類を省くと `misc`、著者を省くと空リストになる。次の項目は省略可能な文字列で、
欠けている場合だけパターンの既定値を使う。年や巻を整数で書くと十進の文字列になる。

| 項目 | 内容 |
| --- | --- |
| `title`, `year` | 表題、発行年 |
| `journal`, `booktitle` | 誌名、収録書名 |
| `volume`, `number`, `pages` | 巻、号、ページ範囲 |
| `publisher`, `edition`, `note` | 出版者、版、注記 |
| `doi`, `url` | DOI、URL |

書式を自作するときは、入力形式による文字の違いに注意する。
例えば BibTeX の `pages={11--16}` は `11–16`、TOML の `pages = "11--16"` は
`11--16` になる。標準書式は `(pages.split "--").join "–"` で両者の表示をそろえる。

## 複数章の論文で和文の書式を保つ

[改ページの論文](../yumark_article/main.yu)では、最初の章で「固定行の改ページ」を、
次の章で「固定行の改ページと最適性」を引用し、最後の章で一件目を再度引用する。
この論文の書誌を [refs.bib](refs.bib) に移しても、次の手順で元の句読点と版面を保てる。

1. Playground の Yumark で改ページの論文を開く。編集中の原稿があれば先に「保存」する。
2. 「ファイルを取り込む」で `refs.bib` を追加する。ネイティブで組む場合は親の `main.yu` と同じ場所に置く。
3. [結論](../yumark_article/conclusion.yu)の冒頭から `emit` の直前までを次の定義に置き換える。

```yu
my cite {authors, title = "無題", journal = "", year = ""} = {
    my date = if year == "": "年不詳" else: year + "年"
    (authors.join "・") + "「" + title + "」" + journal + "、" + date + "。"
}
my articles = references cite "refs.bib"
my books() = paragraph with_size(bibliography articles, 9): para {align:"left",indent:0,before:3}
```

「PDF」で二ページ目の末尾を見る。一件目の表示は次のようになる。

> [1] Yulang「固定行の改ページ」Yumark の文書値と描画、2026 年。

「保存」で各章と書誌を一緒に保存できる。誌名を直すときは `refs.bib` のタブを開く。

## 独自形式を読む

例えば `refs.txt` に `check:検算|rules:規則` と書き、次の定義を使う。
区切り文字を含まないデータのための短い例である。読み手が `entry key text` の
リストを作れば、引用順の処理やリンク、登録漏れと重複の診断をそのまま使える。

```yu
my read_entries path = {
    my source = resource::read path
    (source.split "|").map: \item -> {
        my (_,key,text) = builtin::str_partition item ":"
        entry key text
    }
}
my articles = read_entries "refs.txt"
```

## 読み取りを差し替える

`resource::read` は読み取り専用の effect である。次の定義と
`\bibliography(articles)` を使うと、`virtual.bib` が手元になくても
「規則」「検算」の二件を表示できる。見出し `#:works` は同名の参照値を
宣言するため、ここでは文献一覧を `articles` と呼んでいる。

```yu
my short {title = "無題"} = title
my articles = catch references short "virtual.bib":
    resource::read path, k -> k "@misc{rules, title={規則}} @misc{check, title={検算}}"
```

この例の handler は `catch` 内のどの読み取りにも同じ文字列で答える。
処理されなかった読み取りには組版側が答える。ブラウザでは原稿セットにある
資料だけを読み、ネイティブでは親原稿の位置を基準にする。

従来の `bibliography [work …]` と `bibliography_with mark format books` も利用できる。
文献一覧は一原稿に一つ。標準の読み手は UTF-8 のファイルを対象とし、項目内の改行や
タブを空白に置き換える。BibTeX の読み取りには biblatex を使い、書式は
[標準の Yulang 関数](../../lib/std/yumark/typeset.yu)で定める。
外部の TeX コマンドや .bst ファイルは実行しない。

## 検査

リポジトリのルートで実行する。Python の pypdf、mutool、kpsewhich、
Latin Modern Math、原ノ味明朝 Regular と原ノ味角ゴシック Medium を使う。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
binary="${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf"
"$binary" --flow examples/yumark_sources/main.yu /tmp/sources.pdf
"$binary" --html examples/yumark_sources/main.yu /tmp/sources.html
python3 -B tools/census/yumark_sources.py "$binary"
```
