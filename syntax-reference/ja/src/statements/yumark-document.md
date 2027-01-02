# Yumark document grammar

## 1. 権限と対象範囲

第1～9節はdocコメント宣言内の`syntax-v0`のYumark文法を定める。
Authoritativeな`notes/design/2026-09-01-doc-comment-yumark-addendum.md`、`notes/design/oracles/2026-09-01-yumark-draft.md`、および後続amendmentが統治する。
envelopeとStatement dispatchは[Doc-comment declaration](doc-comment-declaration.md)で定める。
rendering、macro expansion、document attachment semanticsは対象外である。

実行用の引用と末尾原稿には、付記の規則を適用する。

## 2. Block grammar

```text
YumarkDocument := YumarkBlock*
YumarkBlock := BlankLine | Section | List | Quote | CodeFence
             | Paragraph | Command | My | Use | IfChain
```

section headingはline startの`#`列で始まる。
implicit sectionは同じlevel以上の次のsection boundaryまでをbodyにする。
terminal `:`を持つexplicit sectionはstrictly deeperなbodyを要求し、対応するsection closeを持てる。

list itemはmarkerと一つの`YmListItemBody`を持つ。
sibling marker、dedent、parent boundaryがitem bodyを終える。
quoteはprefix formとexplicit fenced formを持ち、depthとopener columnがcloseを決める。
blank lineは`YmBlankLine`として保持し、ordinary text lineの連続は`YmParagraph`になる。

## 3. Inline grammar

```text
YumarkInline := Text | Group | Link | Image | Apply | Reference
              | Emphasis | Strong
```

`[...]`はinline group、`[label](destination)`はlink、`![label](destination)`はimageである。
`*...*`と`**...**`はemphasisとstrongであり、longest-firstで選ぶ。
inline applyとreferenceはdocument argumentまたはYuami argumentを持てる。
line-doc modeはblock starterを無効にし、最初のphysical newlineで終わる。

## 4. Raw fence

triple-backtick openerはmarker、info、opening newline、raw text、recovered closeを持つ`YmCodeFence`を作る。
raw bodyではYumark inline grammarもYuami grammarも動かない。
closeはopener columnにあるexact triple backtickだけである。

フェンスの言語指定の先頭語が`yuami`または旧名の`yulang`と完全に一致するとき、同じ言語を選ぶ。
そのbodyをcanonical Yuami adapterへ収束させる処理はO6 gateへdeferされており、Gate 6はbody factを捏造しない。

## 5. Commands、`do`、`\if`、`\my`、`\use`

general commandはbackslashとnameで始まり、Yuami argumentとdocument argumentをソース順に持てる。
immediate document argument、`do`、local body、またはYuami argument後のdocument/bodyがpromotion formを決める。
local bodyはbraced documentまたはstrictly indented documentである。
`do` captureはinitiating commandの`YmDoCapture`となり、後続のsibling blocksをソース順に所有する。

`\if`は`YmIf`、0個以上の`YmElsif`、任意の`YmElse`を持つ`YmIfChain`を作る。
conditionは`YmIfCondition`または`YmElsifCondition`の中のcanonical Yuami expressionである。
各branch bodyはlocal Yumark documentであり、branch boundaryはinner bodyにconsumeされない。

`\my`はbareまたはparenthesized headを持つ。
headは`YmMyBindingHead`内のcanonical `Pattern`である。
bodyはinline expression、indented expression、braced document、indented documentのいずれか一つである。
`\use`はparenthesizedまたはsemicolonで終わるbare formを持ち、canonical `UseTree`を所有する。

## 6. Embedded Yuamiの所有権

Yumarkはcanonical Yuamiを次のclosed adapter homeだけに置く。

| Yumark owner | canonical Yuami child |
| --- | --- |
| `YmYulangArgs` | command/reference call arguments |
| `YmInlineApplyArgs` | inline-apply arguments |
| `YmMyBindingHead` | `Pattern` |
| `YmMyExpressionBody` | `OperatorChain` |
| `YmUse` | `UseTree` |
| `YmIfCondition`, `YmElsifCondition` | condition `OperatorChain` |

embedded Yuamiは新しいpublic `Root`、`Statement`、declaration dispatchを開かない。
raw fence、`YmDocArg`、plain textではYuami parserを起動しない。
delimiterはYumark wrapperが一度だけ所有し、canonical childは同じcloseのMissingを重複させない。

## 7. Source-order Rowan schema

`YmDoc`はrecovered blockをソース順に持つ。
主要な直接child順は次のとおりである。

| form | 直接child順 |
| --- | --- |
| section | heading、implicit/explicit `YmDoc` body、任意のsection close |
| list item | marker、`YmListItemBody` |
| quote | opener/prefix、document、explicit formだけrecovered close |
| raw fence | open marker、info、opening newline、raw text、recovered close |
| general command | head/arguments、任意の`YmCommandBody`、任意の`YmDoCapture` |
| `\my` | `YmMyBindingHead`、exactly one body form |
| `\use` | backslash/name、route、bare formではterminating semicolon |
| if-chain | `YmIf`、`YmElsif`*、`YmElse`? |

direct CSTは一つのiterative grammarからstreamされる。
section、list、quote、group、body、argumentのnestingは明示的なframe stackを使い、Rust recursionのdepth limitを言語制限にしない。

## 8. Recovery vocabulary

recovery nodeはgeneric `Missing`または`Error`である。
typed identityは`YumarkOwner`と`YumarkSlot`の組で保持する。

```text
YumarkOwner := DocComment | Section | List | ListItem | Quote | CodeFence
             | InlineGroup | InlineLink | InlineImage | InlineApply
             | InlineReference | Emphasis | Strong | Command | My | Use
             | DocArgument | DoCapture | IfChain | IfBranch | ElsifBranch
             | ElseBranch

YumarkSlot := Starter | Name | Head | Arguments | Condition | BodyIntroducer
            | Body | Destination | BranchPredecessor | ClosingDelimiter
            | SectionClose | QuoteForm | ExpressionBody | Route | Terminator
```

missing delimiterはzero-width `Missing`である。
malformed raw runはactive frameのsafe stopまでのnon-empty `Error`である。
safe stopはnewline、active close、block-doc close、quote boundary、list sibling/dedent、fence close、command-body boundary、EOFである。
一つのcommitted recovery recordは同じrangeのgeneric recovery node一つを作る。

## 9. 例と構成

````yuami
---
# Section
- first
- second with **strong** and [link](target)
> quote
\note[document argument]
\if(condition){shown}\else{fallback}
```text
raw *not emphasis*
```
---
````

第2節の`YumarkDocument`は、[docコメント宣言](doc-comment-declaration.md)の行形式とブロック形式で使う。
[構文の内容モデル](../conventions/syntax-content-model.md)と[回復のtopology](../conventions/recovery-error-invalid-topology.md)も参照する。

## 引用式

式の位置で`'[`は行内文書を、`'{`はブロック文書を始める。
それぞれ`]`と`}`で閉じる。
引用の途中で改行してもよい。
閉じ記号がないときは入力の末尾で診断する。
コマンドに渡すYuamiの引数の中では、引数の文法に従って区切りを読む。
未対応のコードフェンスは文書内で診断する。
フェンス内の文字で引用が閉じることはない。
型の位置では`'[ask]`は引き続き効果行を表す。

ブロック文書では空行で段落を区切る。
改行が1個あるだけでは、埋め込んだ参照はブロックコマンドにならない。

## 付記　実行用の引用と末尾原稿

実行用の記法は[文書値の仕様](../../../../spec/yumark.md)に従う。
ブロック引用と`...`に続く末尾原稿では、行頭に見出しや箇条書きを書ける。
半角空白やタブで字下げしてもよい。

本文や見出しの題名では、`12--34` を「12–34」、`A---B` を「A—B」と組む。
単独のハイフンは残る。2本のハイフンをそのまま見せるには行内コードを使う。
数式、コード、文字列、リンク先、URL、見出しのIDは変わらない。

### 見出し

```text
HeadingLine := Indent '#'+ (':' Name)? Space Title
```

`##:key 題名`は`heading 2 "key" "題名"`を呼び出す。
先頭に並ぶ`#`の個数が深さになる。
`## 題名`のようにIDを省くと、第2引数は空文字列になる。
`:`を書く場合は、直後に空白を挟まずにIDを書く。
`Name`は次の空白までの空でない参照名である。
題名は行末または引用の終端までのプレーンテキストで、数式やコマンドを解釈しない。

標準の`article`では、最初の`#`とその下の最初の`##`に`1`、`1.1`と番号を付ける。
最初の`#`から直接`###`に進むと、飛ばした階層を`0`として`1.0.1`になる。
目次にはIDを付けた見出しだけが載る。

### 箇条書き

番号なしの項目は`-`で始める。
番号付きの項目は半角数字を1個以上並べ、その直後に`.`を書く。
どちらも記号の直後に半角空白を置く。

```text
ListMarker := '- ' | [0-9]+ '. '
```

親項目より深く字下げした行は、記号があれば子項目を始め、なければ項目の本文を続ける。
字下げを増やす幅に決まりはない。
継続行では字下げを取り除き、直前の改行を残す。
記号の位置を前の階層に戻すと、その階層の次の項目になる。
同じ階層で記号の種類を変えると、新しい箇条書きとして番号を数え直す。
空行で入れ子を含む箇条書き全体が終わる。

各項目は通常の呼び出し`list_item info body`になる。
著者は`list_item`を原稿で定義できる。
`body`は評価を保留した行内文書で、数式や行内コマンドを含められる。
`info`は次のフィールドを持つrecordである。

| フィールド | 値 |
| --- | --- |
| `depth` | 最も外側を1とする深さ |
| `kind` | 番号なしなら`"-"`、番号付きなら`"."` |
| `number` | 同じ階層で1ずつ増える番号。番号付きなら先頭項目の十進数、番号なしなら1から始まる |
| `first` | 最も外側の先頭項目だけが`true` |

次の抜粋では、継続行と子項目を同じ幅だけ字下げしている。

```yuami
3. $x$を測る。
  単位も記録する。
  - 長さはメートルで表す。
1. 測定値を比べる。
```

2行目は項目3の本文に含まれる。
子項目の`info`は`{depth:2,kind:"-",number:1,first:false}`になる。
末尾の項目は親と同じ階層に戻るので、`1.`と書いても`number`は4になる。

### 字下げした文書と局所定義

ブロック引用と末尾原稿では、コマンドに渡す最後の`{本文}`を、行末の`:`と字下げで書ける。
本文の最初の行はコマンドの行より深く字下げする。
その幅を本文の基準とし、基準の字下げは本文の文字に含めない。
空行は段落を区切る。
空行を除き、字下げが基準より浅くなった行から外側の文書に戻る。
入れ子の末尾でも、行末の`:`の後には字下げした本文が必要になる。
次の抜粋で`本文`を省くと、`\f(2):`の本文がないという診断が出る。

```yuami
\outer:
    \f(2):
        本文
外側の段落
```

左列の表記では、次の行から`本文`を字下げする。

| 行末までの表記 | 波括弧を使う表記 |
| --- | --- |
| `[題]:f:` | `[題]:f{本文}` |
| `\proof:` | `\proof{本文}` |
| `\theorem(ref="odd"):` | `\theorem(ref="odd"){本文}` |
| `\theorem:odd:` | `\theorem:odd{本文}` |
| `\figure:plot[題]:` | `\figure:plot[題]{本文}` |

末尾原稿の直下では、表の最後の2例がそれぞれ`odd`と`plot`を参照値として宣言する。
`\title: Name`は同じ行の文書を、`\ref:name`は文字列`"name"`を渡す。

`\my d { … }`と`\my compare h { … }`では、波括弧で囲んだ部分がブロック引用になる。
`\my d:`と`\my compare h:`の後で改行し、本文を字下げしてもよい。
次の抜粋では、`compare`が返した文書値を2回使う。

```yuami
\my compare h:
    \my data = sample h;
    \summary(data)。

\my d = compare 2;
\d

\d
```

`compare 2`は`sample 2`の評価を保留した文書値を返す。
`\d`だけの段落は周囲の描画先でその文書を描くので、`sample 2`は段落ごとに1回ずつ呼ばれる。
`\compare(2)`だけの段落でも、返された文書値を周囲の描画先で描く。

### コマンドと参照

```text
CommandLine   := Indent '\' Identifier ':' Horizontal+ BlockOnLine
NameArgument  := '\' Identifier ':' Identifier ';'?
PostfixCall   := '[' InlineDocument ']:' Identifier
                 ('[' InlineDocument ']' | '{' BlockDocument '}' | '(' CallArguments ')'
                 | IndentedArgument)
IndentedArgument := ':' Horizontal* LineBreak IndentedBlockDocument
```

`CommandLine`はブロック文書の行頭で認識する。
`\author: Name`では、`:`の後に半角空白またはタブを置く。
残りの内容はブロック文書として`author`に渡す。
`BlockOnLine`はその行に収まる空でない文書で、外側の改行や閉じ記号を消費しない。
`NameArgument`は行頭でも行内でも同じく、コロンの直後に識別子を要求する。
`PostfixCall`の右側の角括弧を閉じ忘れた場合はその行で回復する。

### 和文原稿と定理

`std::mark::js` の文書関数は、用紙・文字サイズ・余白の指定を原稿全体に適用する。
`newtheorem` の引数は表示名、カウンタ名、番号を振り直す単位の順に渡す。
カウンタ名をそろえた宣言は連番になる。`newproof` は本文末に証明終了記号を置く。
数式を含む無番号の節には `\section_title[題名]` を使える。

```yu
use std::mark::format::*
use std::mark::typeset::*
use std::mark::*
use std::mark::js::*
use std::mark::print::*

my lemma = newtheorem("補題", "results", "section")
my proof = newproof "証明"
ltjsarticle(size=11, margin=23, manuscript::get())

...

# 実数の性質

\lemma(ref="square"){任意の $ x ∈ bb(R) $ に対して $ x^2 ≥ 0 $ となる。}

\proof{二乗は常に非負である。}
```

本文の脚注には `\footnote[原論文の $ x_i $ を参照。]` を使う。
`\footnote(number=7)[補足]` はこの注だけを 7 にし、次の自動番号は進めない。
本文の番号がある行に合わせて、脚注をページまたは段の下に配置する。
注の中に強調、数式、参照、リンクを書ける。注は一つの段落内に収め、入れ子にしない。
TeX には `\footnote{…}` または `\footnote[7]{…}` を出力する。

`\need_lines(4)` は次の段落や見出しの前で残り4行分を目安に改ページを調整する。
`\need_lines(exact=true, 4)` は空きが足りなければ改ページする。
TeX出力ではそれぞれ `\needspace` と `\Needspace` に対応し、`fill=true` で `\Needspace*` を選べる。
行数は1から1024までの整数を指定する。片面の和文クラスでは `\titlepage:` の次のページを本文の1ページ目と数える。

和文を含む AMS 論文には、例えば
`amsart(size=11, japanese="uplatex", manuscript::get())` と書ける。
`japanese="platex"` は pLaTeX の明朝・ゴシック用の字幅と文字間隔を使う。
`"uplatex"` は upLaTeX の横組みの字幅を使う。どちらも欧文・数式と節番号には
AMS 論文の設定を保つ。指定を省いた場合は `"auto"` で、従来のフォント選択を使う。
TeX への書き出しでは指定したエンジンを先頭のコメントに記録し、DVI を dvipdfmx で PDF にする。

単独の別行数式が余白を使うときも、通常は紙の左右に1emずつ残す。
番号のない式が右余白だけでは収まらないときは、文字を縮めずに1行で収まるなら、必要な分だけ最大1em左に寄せる。
`jsarticle(overfull="tex", manuscript::get())`を指定すると、式の左端を保ち、左右どちらのページでも紙に収まる範囲で右端の1emも使う。
この指定はTeX式で組む段落のはみ出しにも効く。
表、枠内の数式、段組みの数式と`display_breaks="yumark"`の数式が使う余白は変わらない。

和文の段落でダッシュを全角の幅で組むときは、`std::mark::print`の`ja_dash`を使って`Arzelà\ja_dash;Ascoli`と書く。
upLaTeXに書き出すと`Arzelà–Ascoli`になる。
欧文の単語をつなぐ通常の`--`と`–`は欧文の幅を保ち、TeXには`--`で書き出す。

本文の`¼`、`½`、`¾`は和文の中でも欧文の分数記号として組む。
たとえば`3½時間`は`3`と`½`の間を空けず、TeXには`3\textonehalf{}時間`と書き出す。
`¼`と`¾`はそれぞれ`\textonequarter{}`と`\textthreequarters{}`になる。
upLaTeXの原稿で直接入力した分数記号の和文幅を保つには、
`\ja_quarter;`、`\ja_half;`、`\ja_three_quarters;`を使う。
たとえば`3\ja_half;.1`では数字と分数の間に和欧文間の空きが入り、TeXには`3½.1`と書き出す。

和文のjs系の本文では、`← ↑ → ↓ ↔ ↖ ↗ ↘ ↙ ⇐ ⇒ ⇔`を直接書くと和文書体の全角で組む。
たとえば`(a)⇒(b)`は矢印の両側に和欧文間の空きが入り、TeXにも同じ文字で書き出す。
数式では`$ P => Q $`が`\Rightarrow`、`$ P implies Q $`が`\implies`になる。

AMS 論文と `article`、和文の js 系クラスでは、数式の `:` は TeX の `:` と同じ関係記号になる。
たとえば `jsarticle` では `$ f:X arrow.r Y $` を `$f:X\to Y$` として組む。
写像の `\colon` に対応する書き方は `$ f colon X arrow.r Y $`。
後者は左に 2mu、右に 6mu の空きを入れる。この空きは添字の中でも残る。
従来の原稿で写像の空きを保ちたい箇所は `:` を `colon` に書き換える。
`:=` と `=:` はそれぞれ 1 個の記号として扱う。

`$ X perp Y $` の `perp` は TeX の `\perp` に対応し、関係記号として前後を空ける。
`⊥` を直接書いても同じ意味になる。単独の記号 `\bot` と `\top` には `bot` と `top` を使う。
たとえば `$ a bot b $` と `$ a perp b $` は記号の形が同じでも組版時の間隔が異なる。

`$ P iff Q $`の`iff`は`\iff`、`implies`と`impliedby`はそれぞれ`\implies`と`\impliedby`に対応する。
どれも長い二重矢印の左右に5muずつ空きを加える。
矢印だけを置くときは`arrow.l.r.double.long`、`arrow.r.double.long`、`arrow.l.double.long`を使う。

長い矢印の名前に`.not`を付けると、矢印の幅を保って斜線を重ねる。

| 向き | 一重矢印 | 二重矢印 |
| --- | --- | --- |
| 左 | `arrow.l.long.not` | `arrow.l.double.long.not` |
| 右 | `arrow.r.long.not` | `arrow.r.double.long.not` |
| 左右 | `arrow.l.r.long.not` | `arrow.l.r.double.long.not` |

`x arrow.r.long.not y`はTeXの`x\not\longrightarrow y`に対応する。
短い矢印の`arrow.r.not`は`\nrightarrow`に対応する。

引数の中で数式のコンマを打つには`comma`と書く。
たとえば`inline(a comma b)`は`inline`に式を1つ渡し、TeXにはコンマを`,`で書き出す。
引数の外では従来どおり`$ a,b $`と書ける。
`","`と引用符で囲むと本文用のコンマになる。

数式の`\#T`は`$ hash T $`と書く。
定理の本文が斜体でも、番号記号は立体の数式書体で組む。
`"#"`は周囲の本文書体を使う。

`$ 1,2,dots $`や`$ a+dots+b $`では、次の記号に応じて三点リーダーの高さを選ぶ。
後者は加算記号の前なので、点が中央に並ぶ。
TeXには`\dots`と書き出すため、TeX側で次の記号を編集したときも高さが切り替わる。
高さを固定するときは`\ldots`を`dots.h`、`\cdots`を`dots.h.c`と書く。

`amsart(mathtools=true, manuscript::get())` は、`underbrace` と `overbrace`
の波括弧と式の間を 0.7ex、外側を 0.5ex にする。省略時は両方とも 3pt。
指定した場合は、TeX に書き出すときにも `mathtools` を読み込む。
大きさを指定する括弧は、例えば `$ big(paren.l) x+y big(paren.r) $` と書く。
`Big(mid)` は `\Bigm|` に対応し、関係記号として前後を空ける。
`Big(bar)` は `\Big|` に対応する。どちらも `big`、`Big`、`bigg`、`Bigg` の4段階を選べる。

`lr(brace.l x brace.r)`では、波括弧が中の式の高さに合わせて伸縮する。
中の式が`x`だけでも、TeXには`\left\{x\right\}`と書き出す。
波括弧の高さを固定するには、TeXの`\{x\}`に対応する`fixed(brace.l x brace.r)`を使う。

`lr(brace.l x middle(bar) P(x) brace.r)` は `\left\{x\middle|P(x)\right\}` に対応する。
`middle(bar)` は `lr` の左右の区切りと同じ基準で伸縮する。両側の空きは `thin` などで明示する。
`lr((a middle(bar) b middle(bar) c))` のように複数の区切りを置ける。

`lr((x))^(1 slash 2)` は `\left(x\right)^{1/2}` に対応する。
括弧が通常の高さに収まる場合も、上付き・下付きの基準は括弧を含む式全体になる。
`(x)^2` では閉じ括弧が基準になる。

数式の `a space b` は TeX の `a\ b` に対応する。本文書体の単語間の幅を空ける。
`a " " b` の引用符内の空白は本文の一部として扱い、TeX にも `\text{ }` として出力する。

`x hspace(38mm) y`は横に38 mm空け、TeXには`\hspace{38mm}`と書き出す。
`hspace(-0.5em)`は後続の式を0.5 em左に寄せる。
小数第3位まで指定でき、単位は省略できない。
絶対値の上限は`350mm`、`1000pt`、`100em`である。
TeXから取り込むときは、星のない`\hspace`に数値と単位を指定する。

ノルムの `|| x ||` は TeX の `\|x\|`、`fixed(|| x ||)` は
`\lVert x\rVert` に対応する。前者は通常の記号、後者は開き括弧と閉じ括弧の間隔で組む。
`lr(|| x ||)` は `\left\|x\right\|` と同じく中身に合わせて伸縮する。
`lr(|| x ||)_((d))` では、添字の `(d)` がノルム全体に付く。
以前の `lr(|| x ||)` も伸縮するので、固定したい場合は `fixed(|| x ||)` に変更する。

TeX の文書クラスでは、`lr(floor.l frac(x,p) floor.r)` は分数に合わせて床関数の括弧を
伸ばし、直後のコンマとの間に細い空きを入れる。通常の高さなら
`fixed(floor.l frac(x,p) floor.r)` と書く。二項係数を `fixed((binom(n,k)))` と
囲むと、外側の丸括弧だけ高さを固定する。

`op("arg min")` や `limits("ess sup")` は英単語の間に3muの空きを入れる。
TeXに戻すと、それぞれ `\operatorname{arg\,min}`、`\operatorname*{ess\,sup}` になる。
単語は半角空白1個で区切る。数字や句読点を含む名前は文字列として組む。

`bin` は式全体を一つの二項演算子として組む。
`$ A bin(triangle.t) B $` は三角形の両側を空け、TeX には `A \mathbin{\triangle} B` と書き出す。
`bin(negthin compose negthin)` のように、演算子の中にも空きを指定できる。

余りを求める二項演算子は `$ x bmod n $` と書く。TeX には `x \bmod n` と書き出す。
添字の中でも演算子の両側に 5mu ずつ空く。名前付きの演算子 `op("mod")` は
`\operatorname{mod}` に対応する。
`std::mark::ams::math` の `pmod`、`pod`、`modulo` は、それぞれ
`\pmod`、`\pod`、`\mod` に対応する。`$ a equiv b pmod(p^2) $` のように書く。
`brack(n,k)_q` は角括弧の二項係数を表し、TeX には `\genfrac{[}{]}{0pt}{}{n}{k}` と添字を書き出す。

`std::mark::bibliography` の `\bibtex("tjm", "refs.bib")` は
著者の姓・名の頭文字、年、表題の順に照合して番号を付ける。
表題の大文字と小文字を保ち、雑誌名の後に巻と年を並べる。
書籍では叢書名・巻・版・出版地も使う。TeX には引用した文献を
`thebibliography` として展開する。外部の `.bst` を実行する必要はない。

`\enlarge_page(lines=2)` は、その位置を含むページだけ本文を2行分長くする。
`\enlarge_page(points=-3)` は3 TeX ポイント短くする。`lines` は本文の行送りに従う。
TeX 出力では `\enlargethispage{2\baselineskip}` と `\enlargethispage{-3pt}` に対応する。
`compact=true` は星付きの指定で、伸縮できる縦の空きを詰める。
ネイティブ版の対象は1段組の本文で、下余白の範囲内まで広げられる。

`\graphic(width=80, "chart.png")` は原稿と同じディレクトリの図を段幅の80%以内で配置する。
ネイティブ版ではPNGとJPEGのほか、1ページのPDFも使える。
`points` と `height` はPDFポイントで指定する。
`\graphic(height_percent=84, "chart.pdf")` は図の高さを本文領域の84%以内に収める。
用紙や余白を変更すると高さの上限も変わる。
正の `height_percent` は `height` より優先する。HTMLでは表示領域の高さを基準にする。
図は縦横比を保つ。
キャプションは `\figcaption(ref="chart"){図の説明}` と書く。
欧文の `article` と `xearticle(english=true, ...)` では、図表を本文と同じ大きさで
「Figure 1: First plot」「Table 1: Small sample」のように組む。
`\figcaption` と `\tablecaption` の番号は文書を通して図と表で別々に数える。
和文の図表を「図1: 説明」のように本文サイズで組むときは、クラスに
`ltjsarticle(captions="colon", manuscript::get())` と指定する。
既定の `captions="class"` は和文クラスの小さな文字と全角の空きを使う。
番号を付けない図には `\figcaption(numbered=false){説明}` と書く。

和文クラスの柱には `left_head` と `right_head` で文字列を置く。
左右を本文と同じ大きさにするには `head_size="normal"` を指定する。
既定値は `"small"`。片側だけ変える場合は `left_head_size` または
`right_head_size` に `"normal"` または `"small"` を指定する。

`std::mark::print` の `\small[注記]` は文書の基本サイズに従う。
`\fontsize(8.5)[注記]` は8.5ポイントを指定する。段落全体を
`\fontsize(leading=11.0, 8.5)[本文]` で囲むと、行送りも11ポイントになる。

`std::mark::beamer::theme` のスライドでは、`\block[定義]{本文}`、
`\alertblock[注意]{本文}`、`\exampleblock[例]{本文}` で見出しと本文を一緒に書ける。
角丸の枠は冒頭で一度、たとえば
`my alertblock = rounded_block(ink(255,255,255), ink(130,40,20), ink(255,245,235))`
と定義する。`ink` は `std::mark::drawing` から読み込む。
`\column(0.45){...}` 内で `\centering()` を行頭に独立して置くと、
その後の図や本文はその段の中で中央に寄る。
`slide_font(japanese="mincho")` は和文を明朝に、`slide_font(japanese="medium")` はゴシックの Medium に固定する。
標準の Beamer で `slide_font(japanese="ptex")` を指定すると、TeX に書き出した原稿を
upLaTeX で組み、dvipdfmx で PDF にできる。以前の版で作った `.yu` にも適用する。
たとえば `main.tex` なら、`uplatex main.tex` の後に `dvipdfmx main.dvi` を実行する。
図や本文の位置を絶対座標で指定したスライドを含む場合は、書き出したファイルの先頭で
組版エンジンを確かめる。

`beamer(classic=true, font=slide_font(math="sansmath"), manuscript::get())` は
標準 Beamer に合わせ、数式の英字変数をサンセリフの斜体、数字と演算子名を
サンセリフの立体で組む。`upright(Q)` はローマン体を保つ。
この設定で本文と数式からなるスライドを TeX に書き出すと、
`\frame[結果]:` は `\begin{frame}{結果}`、番号のない別行の式は
`equation*` になる。位置を指定した図やパネルは配置を引き継ぐ。
用紙の実寸が標準サイズに一致するときは、たとえば 128 × 96 mm なら
文書クラスに `aspectratio=43` が付く。同じ縦横比でも実寸が異なるときは
`\geometry` で幅と高さを指定する。
`classic=true` で `math` を省くと従来どおりセリフの数式になる。

同じテーマの `\rect_at(0, 0, 160, 90, ink(240,240,240))` と
`\image_at(trim=crop(0.1,0,0,0), 8, 18, 72, 50, "figure.png")` は、
左、上、幅、高さを mm で指定する。`crop` は左・上・右・下を切り取る割合を受け取る。
`\text_box(align="center", 8, 6, 72, 4, ink(0,0,0))[題]` の4番目の寸法は文字サイズ。
`\speaker_notes{…}` は投影面に出さない。

`std::mark::ams::theorem`の証明と、`std::mark::js`の`newproof`で宣言した証明では、
`\proof(title="[First case]", upright=true):`で見出しだけを立体にする。
TeXには`\begin{proof}[\textup{[First case]}]`と出力する。
終止符は証明環境が補う。
証明の本文と、次の証明の見出しは元の書体を保つ。

本文では、`std::mark::print` の `\textup[(UI)]` で囲んだ部分だけを立体にする。
太さと書体を引き継ぎ、TeX には `\textup{(UI)}` と出力する。
太さと書体も標準に戻すときは `\textnormal[(UI)]` を使う。

`std::mark::ams::theorem` で参照や数式を含む証明の見出しには、証明の冒頭で
`\proof_heading[Proof for $x = 0$.]` を使う。`\qed_here()` は直前の別行式に証明の終端記号を置く。
`std::mark::bibliography` の `\bib_at("key", "p. 15")` はその引用だけにページを添える。
節記号や数式を添えるときは`\bib_note("key")[\section_sign;3$ frac(1,2) $.1]`と書く。
`std::mark::print`の`\section_sign;`は欧文書体の節記号で、TeXの引用注にも`\S`で戻る。
和文書体の`§`を使うときはそのまま書く。
`\bibliography_as(english_reference, books)` で英語の項目書式を指定できる。
`std::mark::print` の `\flushright:` と `\flushleft:` で、字下げした段落を右または左にそろえる。
途中の `\newline()` は同じ段落内で改行する。空行を挟んでも字下げした範囲は一つの環境に戻る。

手入力の `\bibitem` は `\reference_list("References"){…}` または `\reference_section("参考文献"){…}` にまとめる。
`A. Writer. \newblock()Title.` のように、文献内の区切りを `\newblock()` で残せる。
その直前の空白は通常の単語間の空きで、クラスが決める区切りの幅に加わる。
AMS の `\reference_list(style="amsplain", widest="1", "References"):` では、
`\bibitem("one", "1")` の番号を一覧で `1.`、本文の `\citation("one")` で `[1]` と表示する。
`widest="99"` ならピリオドを含む `99.` の幅を確保する。`style` を省くと一覧でも `[1]` となる。

`std::mark::js` では、宣言部に `my step = step_heading("Step", "proof")` と書き、
本文で `\step:first[（準備）]まず $ x $ を選ぶ。` と呼び出す。
番号と見出しは本文と同じ段落に置かれる。`\number_ref:first;` はその番号を参照する。
`step_heading("カード", "card")` の「カード」と番号の間には和欧文間の空きを使う。
`Step` のような欧文の末尾には単語間の空きを入れる。名前の末尾に明示した空白は保つ。
`\smallskip()`、`\medskip()`、`\bigskip()` は独立した段落間の空きを入れる。

`std::mark::js` で数式索引の書式を `my entry = formula_entry(limit=0.5)` と定義できる。
本文に `\entry[加法][$ x+y $][第一]` と書くと、式の幅が行幅の半分を超えたときだけ次の行に送る。

和文クラスの `\minipage:` は段幅いっぱいに、見出し、コードやその解説をひとまとまりにして置く。
PDF で一段に収まらない場合は途中で改ページできる。TeX では `minipage` 環境になる。
`\minipage(width=0.91, frame=true):` は本文幅の 91% を内幅にして中央に置き、外側に枠を描く。
`width` は 0.02 から 1 までの割合で、指定すると中央に置く。`frame` を省くと枠は付かない。
左右の幅を決めて並べる場合は `\minipages(widths=(0.45, 0.5), divider=true){左}{右}` と書く。
`\description:` の項目に `- \term[$ F_i $] 写像の族` と書くと、用語と説明を分けて組む。
用語を省いた項目の説明も同じ位置から始まる。

番号付きリストや箇条書きでは、項目の先頭に置いた `\term` が番号や記号に代わる。
たとえば `\enumerate:` の中で `- \term[\strong[Q.]] 質問` と書くと、
太字の Q. が付き、次の項目の番号は進まない。TeX には `\item[\textbf{Q.}]` と出力する。
ラベルには数式も使える。空の `\term[]` は無印の項目を作る。

`std::mark::print` の `\bookmarks(numbered=true, depth=3, open=2)` は PDF のしおりに
節番号を付け、深さ 3 までを収録し、最初は 2 まで開く。
`\subsection_title(bookmark=2, bookmark_title="概要")[研究計画の概要]` のように
本文の見出しとしおりの題名を分けられる。番号のない見出しを繰り返すときは、本文の前で
`my topichead = heading_style(above=1.6, below=0.5, keep=4, "topichead")` と定義して
`\topichead(level=2, ref="topic:a")[対象]` と書く。上下の空きは ex 単位、
`keep` は見出しの前に確保したい行数。TeX では共通の書式を一度だけ定義する。

本文の行を増やさずに案内を置くときは、移動先の直前に `\bookmark("読み方")` と書く。
階層を指定する例は `\bookmark(level=2, "実装の比較")`。同じ段落を指す項目は記述順に並ぶ。
和文クラスの `\paragraph_title` と `\subparagraph_title` はそれぞれ深さ 4 と 5 で、
番号付きの見出しはしおりの収録範囲に応じて現れる。
段落見出しと本文の間にラベルや字の大きさの指定を挟んでも、本文は見出しの横から始まる。

抜粋の節番号を引き継ぐときは、見出しの前に `\set_counter("section", 3)` と書く。
続く `#` から第 4 節が始まる。`\add_counter("section", -1)` は現在の値を 1 戻す。
対象は `part`、`chapter`、`section`、`subsection`、`subsubsection`、
`equation`、`figure`、`table`。親見出しを進めると子の番号は最初に戻る。
たとえば `\set_counter("figure", 25)` の次の図は「図26」になる。
図表を章ごとに数える場合はキャプションに `chapter=true` を付ける。

同じ段落内の明示改行は `前の行\newline()次の行` と書く。ソースを読みやすくするための
通常の折り返しと区別でき、TeX に戻すと `\newline` になる。

実行用文書では、情報文字列の先頭が `listing` のフェンスをコードとして組む。
本文のドル記号やバックスラッシュはそのまま印字する。`first=12` を指定すると
12 行目から行番号を付ける。本文の前に `my codecaption = listing_caption("コード")`
と定義すると、コードの題名と参照先を次のように書ける。題名が付いたコードだけに
掲載順の番号が付く。本文中では `\number_ref:price;` からその番号を参照できる。
フェンスの `first=12` に続けて `numbers=tiny` で小さな行番号、`sep=5pt` で番号との間隔、
`indent=2em` でコードの左余白を指定できる。枠の `frame=single` は四辺を閉じる。
前後に分けて掲載する場合、前半に `frame=tlr`、後半に `frame=blr` と書くと、
つなぎ目の横線を省ける。ブロック内ではフェンスと一緒に字下げし、
コード固有の空白とタブをその内側に置く。
掲載時に空行を詰めるには、フェンスに `emptylines=0` と書く。
`emptylines=1` は連続する空行を 1 行まで表示する。`emptylines=*1` はさらに
省いた行も行番号に数える。いずれも編集するコードと再出力 TeX の空行は保つ。

````text
\codecaption(ref="price"):
    価格の表示

```listing python first=12
price = "$7"
```
````

### 数式とコメント

数式中の書体は `bb(R)`、`cal(N)`、`scr(F)`、`frak(g)`、`sans(A)`、`mono(X)`、
`bold(x)`、`italic(hi)`、`normal(x)` のように指定する。引数には対応する英数字の列を使う。
`cal` と `scr` は英大文字、`frak` は英字を取る。`normal` は通常の数式用文字を使う。
`upright(Sep)` は立体の数式用英数字を一つの通常の記号として組み、TeX では `\mathrm{Sep}` になる。
`"Sep"` は文章、`op("Sep")` は演算子として扱う。`upright(sin)` に演算子の空きは付かない。
`sans` は `sans(Cov)` のような文字列のほか、`sans(x_i+y)` のような式も取る。
`sans(x_i+frac(y,2)+cal(P))` では添字の `i` と分母の `2` もサンセリフ体になり、
`P` には指定した `cal` が使われる。`mathsf` は `sans` の別名である。
`cancel(x+y)` は式全体に右上がりの取り消し線を引く。

`$ cal(F) subset.eq bb(R), alpha * x^* $` のように記号を名前で入力できる。
数式内で `*` は演算子、`"*"` は引用した文字である。`mathcal(F)` と `mathbb(R)` は
`cal(F)` と `bb(R)` の別名である。`bold(X)` は立体、`bold(italic(X))` は斜体の太字を組む。
ギリシャ文字には `bold(Gamma)` や `bold(theta.alt)` を使える。
`root(3,x)` は根指数を先に、根号の中身を後に取る。

TeX の移行では、短いラベルを参照できる名前に置き換える。たとえば `\label{eq:height}`
の付いた式は `$$:eq_height` で始まる。ラベルは宣言になるので、`result` のように
他の名前と衝突しうる場合は `thm_result` のように参照先の種類を補う。
元のキーと移行後の名前は変換時の対応表に記録する。

実行用の別行式では、開始行を次の形にすると導出全体が一つの参照対象になる。

```text
GroupedDisplayStart := Indent '$$:' Identifier? Horizontal* Newline
```

導出は次の行から始まり、通常の別行式と同じ `$$` で閉じる。名前を省いても行ごとの
ラベルは併用できない。開始行に本文や式が混ざると、通常の別行式として読む。

実行用の本文と数式では、行頭または空白の直後の `//` から行末まではコメントである。
`/* … */` は入れ子を許し、閉じ忘れは構文エラーとする。コメントだけの行は字下げと
改行を含めて除く。本文のある行は改行を残す。数式の文字列と見出しの題名は対象外とする。

```text
Cases       := 'cases(' CaseRow (',' CaseRow)* ','? ')'
CaseRow     := Cell ('&' Cell)?
Matrix      := ('mat' | 'bmat' | 'Bmat' | 'vmat' | 'Vmat' | 'matrix') '(' MatrixRow (';' MatrixRow)* ')'
MatrixRow   := Cell (',' Cell)*
Multline    := 'multline(' Cell ',' Cell (',' Cell)* ')'
```

実行用の数式で Cell は空でない式。区切りはその括弧の直下でだけ読む。
Multline は GroupedDisplayStart に続く式全体として書く。
直下に & や行区切りを置かず、各行にラベルを付けない。

```text
Brace        := ('underbrace' | 'overbrace') '(' Cell (',' 'text' '=' Cell)? ')'
LongArrow    := ('xrightarrow' | 'xleftarrow' | 'xmapsto') '(' Cell (',' Cell)? ')'
NamedOp      := ('op' | 'limits') '(' MathString ')'
SubequationStart := Indent '$$::' Identifier? Horizontal* Newline
```

MathString は空でない引用符付きの文字列。波括弧の注記と矢印の上下の注記には数式を書く。
SubequationStart の後は通常の別行式と同じ行区切りと行別ラベルを使い、`$$` で閉じる。
全行に枝番号が付く。親の名前を指定した場合、その参照は先頭行を指す。

```text
Gather := 'gather(' Cell (',' Cell)* ')'
GroupedRows := ('stack(' | 'gathered(') Cell (';' Cell)* ')'
Aligned     := 'aligned(' Pair (';' Pair)* ')'
Split       := 'split(' SplitRow (';' SplitRow)* ')'
SplitRow    := Pair | Cell
Pair        := Cell? '&' Cell
```

`split(x & =a; & =b)` は別行式全体に置く。各行に `&` を一つまで書ける。
`split(x+y; & =w)` の先頭行のように `&` を省くと左の列だけになる。
式番号、ラベル、タグは全体で一つ。TeX 形式の組版では短い導入文の直後も
通常の別行式の空きを取る。LaTeX 出力は `split` 環境になる。

`aligned(x & =a; & =b)` は式の一部にも置ける。各行に `&` を一つ書く。
LaTeX 出力は `aligned` 環境になる。どちらも直下の `;` で行を区切る。
従来の `$$:name` と行区切りの `\` を使う複数行式は従来通りに扱う。

`stack` は左揃え、`gathered` は中央揃えで式の中に一列を置く。`gathered(a,b; c,d)` は
コンマを残して2行になる。空の行や直下の `&` は書けない。各行に番号は付かない。

Gather は通常の別行式、全体で一番号の別行式、枝番号の別行式の全体に書く。
直下のコンマで行を区切り、直下に `&` と行区切りの `\` は書かない。
`\tag("A")`、`\notag`、`\intertext("説明")` は通常の埋め込みである。
論文用の見本では説明の前後に行区切りを一つずつ置く。
