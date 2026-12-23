# Yumark で研究ノートを書く

[一枚の入門原稿](quickstart.yu)（[PDF](quickstart.pdf)）は文書を二度描く例、
[表紙つきの原稿](main.yu)（[PDF](main.pdf)）は三角数の証明を日本語と英語でひとつずつ載せた例である。

[行内コードの原稿](inline.yu)（[PDF](inline.pdf)）は、記法をそのまま見せる場合と、計算して結果を載せる場合を同じページで比べる。

## 一枚目を書く

次の内容を `note.yu` に保存する。先頭で組版を選び、`...` の後に本文を書く。

````yu
use std::mark::format::*
use std::mark::notes::*

write_notes {} manuscript::get()

...

# 与えた式はいつ動くか
: 文書を二度描く

> 文書値を作るとき、埋め込み式はまだ評価しない。
: [Yumark の仕様](https://github.com/momota1029/yulang/blob/899307b75631faa18a25b668e754af1c82e89b2e/spec/yumark.md#L6)

## 計算してから書く

[例] 先に `total` を求めれば、足し算は一度で済む。

```yu
my total = 1 + 2
```
````

`yulang run note.yu -o note.pdf` で組版する。リポジトリから実行する場合は次の手順を使う。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
target/release/yulang run examples/yumark_notes/quickstart.yu -o quickstart.pdf
target/release/yulang run examples/yumark_notes/inline.yu -o inline.pdf
target/release/yulang run examples/yumark_notes/main.yu -o triangles.pdf
```

- `#` の次の行の `: ` は副題、連続する `> ` の直後の `: ` は出典になる。どちらも省ける。
  空行で区切ると `: ` は本文に残る。`##` は小見出しである。
- `[語句]` は角括弧を含めて表示され、`[語句](URL)` は PDF でクリックできるリンクになる。
  出典やリンクの表示にも数式や埋め込みを使える。[実行用の記法](../../spec/yumark.md)を参照。
- `- ` または `1. ` で箇条書きにできる。数式は `$x + 1$`、独立した式は `$$ x + 1 $$` と書く。

## 組版と書体

[研究ノートのテーマ](../../lib/std/mark/notes.yu)は B5 判で左右の余白を各 22 mm とする。
本文の字下げはなく、ページ番号は右下に置く。柱と左下の文字は
`write_notes(left_head="YUMARK",right_head="NOTES",left_foot="2026",manuscript::get())` で指定できる。

同じ行のバッククォート一対で囲んだ部分が行内コードになる。研究ノートでは等幅書体を使う。
[入門原稿](quickstart.yu) の `my answer n = n.show` を使って、次の一行を組んでみよう。
最初の埋め込みは式のまま紙面に残り、二つ目は `3` になる。

```text
`\answer(1 + 2)` の結果は \answer(1 + 2) になる。
```

行内コードでは `[名前](url)` や `$x$` もそのまま読める。閉じ忘れた印は本文に残り、
次の行には影響しない。複数行のプログラムには上の例のように
`yu` のフェンスを使う。`result` のフェンスは結果を青い縦罫の横に置く。
実行した値を置くには、[三角数の例](main.yu)の `\result_box((triangle 7).show)` のように書く。

単純な表は段落の前後を空け、外側にも縦線を置く。二行目は各列にハイフンを三本以上書く。
各列は同じ幅になる。行内コードに含まれる `|` は列を区切らない。式やリンクを含む表、列幅の指定には
`\comparison` と `\row` を使う。

```text
| 段 | 青い点 | 朱色の輪 |
| --- | --- | --- |
| 最初 | 1 | 7 |
| 最後 | 7 | 1 |
```

`yulang run` は通常の Yumark 書体でも動く。見本では原ノ味明朝、IBM Plex Mono Text、
IBM Plex Sans Medium の順に本文用の書体を割り当てた。数式には Latin Modern Math を使った。
四書体が同じディレクトリーにある場合、次の環境変数を組版前に設定する。

```sh
export YUMARK_FONTS=/path/to/fonts
export YUMARK_BODY_FONTS="$YUMARK_FONTS/HaranoAjiMincho-Regular.otf:$YUMARK_FONTS/IBMPlexMono-Text.otf:$YUMARK_FONTS/IBMPlexSans-Medium.otf"
```

`YUMARK_BODY_FONTS` はファイルパスの列で、区切りは Unix では `:`、Windows では `;` となる。
未指定または空なら通常の本文用書体を使う。コード用書体の文字範囲に注意する。
見本の IBM Plex Mono では英数字のコードを使用している。
