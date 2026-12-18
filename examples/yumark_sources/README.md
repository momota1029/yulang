# 書誌データを使う原稿

[本文](main.yu)に文献を挙げる順と、[BibTeX](refs.bib) の登録順を逆にしてある。
本文の最初の引用が [1] になり、同じ文献を再び引用しても番号は変わらない。
末尾の `\bibliography("refs.bib")` のファイル名を `refs.toml` に変えると、
[同じ文献の TOML 版](refs.toml) を使える。ファイル名は親原稿の場所が基準になる。

## 表示を変える

`write_article` の前に次の定義を追加し、末尾を `\bibliography(works)` に置き換える。

```yu
my short {authors, title = "無題", year = "年不詳"} =
    (authors.join "・") + "「" + title + "」" + year
my works = references short "refs.bib"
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
my works = read_entries "refs.txt"
```

従来の `bibliography [work …]` と `bibliography_with mark format books` も利用できる。
文献一覧は一原稿に一つ。標準の読み手は UTF-8 のファイルを対象とし、項目内の改行や
タブを空白に置き換える。BibTeX の読み取りには biblatex を使い、書式は
[標準の Yulang 関数](../../lib/std/yumark/typeset.yu)で定める。
外部の TeX コマンドや .bst ファイルは実行しない。

## 検査

リポジトリのルートで実行する。Python の pypdf、mutool、kpsewhich、
STIX Two Math、原ノ味明朝 Regular と原ノ味角ゴシック Medium を使う。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
binary="${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf"
"$binary" --html examples/yumark_sources/main.yu /tmp/sources.html
python3 -B tools/census/yumark_sources.py "$binary"
```
