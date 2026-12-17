# Yumark 文書の引用式と埋め込み

状態: 引用構文、role による描画、埋め込みの評価時点は確定。段落の判定、`RenderInline` と
`RenderBlock`、形式ごとの出力型と診断は[文書値の仕様](../../spec/yumark.md)を参照する。
以下に残す一つの `Render` を使った案は辞書解決の検討経緯である。

[現行の Yumark 文法](../../syntax-reference/en/src/statements/yumark-document.md)では、
Yumark 文書は doc コメントの内容として現れる。Y2 の
[原文例](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/examples/yumark_lowering_plain_text_poc.yu)
では、同じ文書構文を値の位置で使っている。

```yulang
use std::text::yumark::*

html_tag (render_html_doc '[hello world])
```

Y2 で得られる描画結果は `<span>hello world</span>`。Y3 では文書式の先頭の引用符で構文エラーになる。
Y3 でも、Y2 の引用構文を関数に渡せる文書の値として残す。文書の型は role を使って
実現し、描画の入口として `render` を備える。Y2 の
[描画実装](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/lib/std/text/yumark.yu)
では、描画先の `YumarkFormat` が与える algebra を一度取得し、それを文書の構築関数に渡す。
Y3 での role の具体的な署名や描画先の指定方法は、ここでは固定しない。

複数段落を一つの値として渡すときは、Y2 と同じく `'{…}` を使う。
[Y2 の利用者向け構文例](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/web/docs/ja/reference/std/yumark.md)
と同様、たとえば次の式は空行で区切った二段落を含む。

```yulang
'{
First paragraph.

Second paragraph.
}
```

この形も Y3 の文書引用式として残す。実装時には、二つの段落が一つの文書の
値に含まれ、HTML と Markdown に描画したときに別々の段落になることを確かめる。

## 埋め込みの評価

文書値の構築時には、埋め込み式を評価しない。文書の `render` を呼ぶたびに
埋め込みを評価する。埋め込みの評価に伴うエフェクトは、文書を作る式ではなく
`render` のエフェクト行に現れる。従って、同じ文書を二度描画すれば、
埋め込みは二度評価される。

## 描画先と文書の合成

呼び出し方の候補は `Markdown::render '[hello world]`。描画先を呼び出し側で
指定でき、同じ文書を別の描画先に渡せる。ただし、この表記は現時点で実装された
構文ではない。

タプルで文書の部分をつなぐなら、たとえば
`impl Render Markdown (A, ..B) where Render Markdown A, Render Markdown B`
のように、タプルの描画を先頭要素と残りに委ねる案がある。もう一つは、描画先の
role を呼び出し時に一度解決し、その操作を文書の構築関数に渡す案である。
[Y2 の設計記録](https://github.com/momota1029/yulang/blob/a58eefc31e22141574b6f20c6a5748151c6d79f1/notes/design/2026-07-17-yumark-converged-design.md)
では、文書の構成要素ごとに再帰的に role を解く形と描画先を一度選ぶ形とで、候補照合の回数に
差があった。タプルの形と描画先が静的に分かる場合は、再帰的な辞書を描画前に解決する案を
検証する。長さや入れ子の深さを変えた文書について、候補照合の回数と推論時間を測り、
描画そのものの時間とは分けて比較する。
呼び出し方と、内部で辞書を解決する方法は独立の選択とする。

## 実装の境界

具体的な role の署名、描画先の受け渡し、埋め込みの値を描画先の表現へ変換する規則は、
既存の role と型推論の核で表す。仕様上の選択が必要なところは実装に先立って決める。
まず静的な引用式について、Y2 原文の描画結果を CLI と Playground で照合する。
埋め込みを追加するときは、構築時には実行されず、二度の描画で二度評価されることと、
公開型のエフェクト行に一致することを一緒に検査する。

## ページ参照

確定（2026-12-16、持ち主の回答）。本文中の参照先のページ番号は、先に幅を確保し、
組版後に数字を入れる。数字を入れても本文の折り返しを変えない。
例えば「定理 1 は 9 頁」の参照先が 10 頁に移っても、予約幅に収まる限り、
その数字の補完で定理がさらに別のページへ押し出されることはない。

確定（2026-12-17、持ち主の回答）。Yulang で見本文字列を指定し、その参照と同じ書体・字号で測る。
収まらない場合は参照位置、対象、予約幅と必要幅を示して出力を止める。
HTML の本文では参照先の見出しや式番号にリンクし、目次には見出しへのリンクだけを置く。
[組版の設計](../design/yumark-typesetting.md)と[開発計画](../plan/yumark.md)を参照する。
