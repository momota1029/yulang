# Yumark の文書値と組版の境界

Status: Draft

作成日 2026-12-16。対象は Y3 の描画、印刷用の中間表現と組版。以下の「確定」は持ち主と合意した範囲に限る。
実装と証明の範囲は以下に明記する。[論文を書くまでの開発計画](../plan/yumark.md)と併せて読む。

## 決定の範囲

| 状態 | 内容 | 根拠 |
|---|---|---|
| 確定 | 行内引用 `'[ … ]`、ブロック引用 `'{ … }`、role を使う描画、埋め込みを描画時に評価すること | [引用式の決定記録](../questions/yumark-document-expression.md) |
| 確定 | 単独の埋め込みと文中での描き分け、二つの role、形式ごとの出力型、使用箇所での診断、行内列の二等分と描画順、実装ごとの関連行 | [文書値の仕様](../../spec/yumark.md) |
| 設計方針 | 文書固有の型を消して有限の印刷用データに落とし、Rust 側で組版する。組版用の言語をチューリング完全にしない | 持ち主の設計方針（2026-12-16） |
| 設計方針 | [子モジュールの原稿](#子モジュールの原稿)は子が文書値として送り、親の handler が受け取る | 持ち主の設計方針（2026-12-18） |
| 確定 | 本文中のページ参照には先に幅を確保する。組版後に数字を入れても本文の折り返しを変えない | [ページ参照の決定記録](../questions/yumark-document-expression.md#ページ参照) |
| 確定 | 段落がゼロか複数なら `blocks 'b` に描画済みの段落を入れて一度描く | [段落と埋め込み](../../spec/yumark.md#段落と埋め込み確定) |
| 確定 | 実フォントの送り幅、字形欠落の診断、リンクと紙面 | [最初の PDF](../../spec/yumark.md#実フォントによる最初の-pdf確定横書き一段に限定) |
| 確定 | 等幅の行分割を各段落で決めてから改ページする | [行分割の仕様](../../spec/yumark.md#等幅での行分割確定最初の核に限定) |
| 確定 | 固定行での分割制約、ページ数、余白費用と同点の順序 | [固定行の仕様](../../spec/yumark.md#固定行の改ページ確定最初の核に限定) |
| 検討中 | コマンドの記法、組版命令、数値表現、可変寸法での評価式 | この文書の各提案 |

[既存の文法](../../syntax-reference/en/src/statements/yumark-document.md)と
[doc コメントの決定](2026-09-01-doc-comment-yumark-addendum.md)の範囲は維持する。
doc コメントに書ける構文から、値の位置での型や評価規則を自動で決めない。

## 一つの原稿を二つの形式へ

次は複数段落に対する目標例。描画先の値を文書関数に渡す。

```text
my doc = '{
測定の結果を次に示す。

表の値は同じ入力から計算した。
}

doc html
doc print
```

両方で段落が二つあり、どちらも先頭の段落から始まる。
印刷のための字幅や改ページ位置は、HTML の段落境界に影響しない。
「定理を参照する」という著者の指示は、同じ対象に対する HTML のリンクと PDF 内のリンクにできる。
「何頁か」という印刷固有の問いを HTML にどう出すかは未決。

### 親の要求と辞書の選択

[文書値の仕様](../../spec/yumark.md)に従い、親から必要な role が決まる。
例えば同じ `eq` が文中と独立した段落に現れると、描画先を `F` として、
`RenderInline(F, formula)` と `RenderBlock(F, formula)` の二つの要求が生じる。
同じ role で同一の入力に戻り型だけ異なる二つの実装を置くと、
[§6.3](../../spec/06-roles.md) の入力から辞書を選ぶ規則では区別できない。

核への対応案は次の通り。これは[統合設計 §6](2026-12-15-unified-inference.md)の証明目標である。

1. 引用を読むとき、通常の本文の空行を段落の境界とし、埋め込みの位置を確定する。
   判定のために埋め込みを評価したり、空白を出力から削除したりする必要はない。
   [doc コメントでの段落境界](../../spec/parser-gaps.md)をそのまま流用できるとは限らない。
2. 文書値に埋め込みの計算とその型を保持する。描画先が決まるまで、各要素に形式の
   辞書を要求しない。一般の描画関数では `where` に要求を残し、具体化ごとに
   `Instance` が対応する辞書を供給する。各使用箇所から埋め込みの位置を引けるようにし、
   同じ辞書の解決結果を共有しても診断位置を一つにまとめない。
3. 形式が指定する出力型を `I(F)` と `B(F)` と書く。行内の各結果を `I(F)`、
   ブロックの各結果を `B(F)` として合成できることを検査する。
   埋め込みの計算と描画 method の行を区別し、描画時の両方の寄与を `SafePrefix` で扱う。
   各実装の `repr` を互いに独立に決めるだけでは、同じ形式内での一致を保証できない。

### 行内列の二等分と描画

[行内列の仕様](../../spec/yumark.md#行内列の木と枝の描画確定)に従い、
単独の埋め込みをブロックにする判定を先に済ませる。行内列の葉の数が決まれば
`view_raw` と同じ分割が使える。以前の[タプルによる検討](../../lean/Yulang/TupleRoles.lean)で
必要だった可変長タプルの分解は、この段階では不要である。

[実行例](../../examples/yumark_inline_tree.yu)は `A (B C)` の形で、葉に計算を保存する。
`[_]` を付けた関数引数で、描画時に呼び出し側の handler が処理できる経路を保つ。
`B` を作る計算の `ask`、その描画の `log`、`C` を作る計算の `read` の後に
`JoinInline` を右の枝と根で呼ぶ。HTML の実装は枝ごとに `joined` を使い、
印刷用の実装では数式と枝の描画が純粋である。

```text
html_parts: () -> [ask, joined, log, read] str
paper_parts: () -> [ask, read] int
```

意味上は形式に一つの結合操作 `I(F) × I(F) → I(F)` が必要になる。実験では
左右を形式固有の構造体に詰め、`impl JoinInline html html_pair` のように表現した。
二引数の role の結果を `Format.inline` に結び付ける既存の仕組みを使える。
この符号化だけでは形式ごとに入力の組の型が一意とは限らない。
引用式では `impl JoinInline html` を使い、通常の二つの値引数と結果に
`Format.inline` を共用する。辞書の選択には描画先だけを使う。以前の実験は比較用に残す。

- [InlineTree](../../lean/Yulang/InlineTree.lean) の `balance` は `ListView.half` を使う。
  `leaves_balance` は葉の順序、`schedule_size` は要素数 `n` に対する予定操作数
  `n + max(n − 1, 0)` を与える。再開の複製や中断による実行回数の変化は含めない。
  `render_order` は法則を満たすモナドで、各操作を観測する計算が左、右、枝の順の列と一致することを示す。
- `row` は具体化前に埋め込みの行式と各辞書の行変数を合成する。`row_plan` は
  符号付きの各出現について、二葉以上でだけ枝由来の行を加えることを示す。
  `sound` は `ReceiverOutputs.infer` が受理した再帰する核のプログラムについて、
  `SafePrefix` と、列の各辞書の出力が同じ親の関連型であること、選択された辞書の行と
  列の行の関係を示す。各要求が同じ射影を使うことが前提である。
  クライアントの本体と埋め込みの行式は別途与える。引用式からの生成、本体がこの順で
  実行すること、本体の行と列の行の対応、Rust 実装全体の証明は残る。
- [Rust の fold_inline](../../crates/yu-core/src/effect/nominal/syntax/yumark.rs) は
  分割済みの要素のスライスを受け取り、葉と枝で呼び出し側の処理を実行する。
  [回帰テスト](../../crates/yu-core/tests/script_rows/inline_tree.rs)では木から通常の
  Y3 の束縛を組み立て、型検査と実行で枝の位置、描画先ごとの行、中断と複数回の再開を照合する。
  10 万要素の検査は構造の走査だけを対象とする。
- [QuotedInline](../../lean/Yulang/QuotedInline.lean) は連続する本文をまとめてからの
  埋め込み順、空の引用、描画先だけを引数とする枝の要求を扱う。`demands_exact` と
  `rows_exact` は何度呼ばれる枝でも一つの辞書要求で出現と行を保持できることを示す。
  `sound` は同じ射影を使う行内列について、与えた核の本体の `SafePrefix`、
  各出力の一致と辞書の行を導く。本文の要求の重複除去はこの定理の入力列に残る。
- Rust は引用を描画先を受け取るラムダに変換し、埋め込みも通常の式として扱う。
  単一段落では行内の結果ポートを次の `RenderBlock` のキーにする。
  単独の埋め込みには `RenderBlock` のみを要求する。核では前者は二つの
  `ReceiverOutputs` の要求を持ち、最初の `inline` 出力を次の入力として具体化する。
  段落の分類、具体化時の引き渡し、Rust から核への対応は未証明である。

### 段落列からの辞書要求と実行

[二段落の文書](../../examples/yumark_blocks.yu)では、HTML の出力は `str`、
印刷用は `flow_box` である。後者は段落ごとに一つの文字列を持つ検査用の値である。
`blocks` の宣言は原稿の位置で引く。段落が一つならこの参照は発生しない。
具体化前の辞書要求は `RenderBlock F (blocks B)` と `Format F (block = B)` を共有し、
空の列でも `B` を決定できる。たとえば HTML 用の `blocks int` の辞書では
`blocks str` の要求を満たせない。

- [BlockDocument](../../lean/Yulang/BlockDocument.lean) の `draw_split` は、
  段落数が一つでないとき、任意の位置で分割しても、左、右の順で各段落を描いて
  全結果を最後に一度渡す計算に等しいことを任意の `LawfulMonad` で示す。
  `ordered` は純粋な場合の結果、`requirements_exact` は各段落と全体の要求の所属を扱う。
- `infer` は解決済みの受け手から関連型を引き、段落列の要求を核のプログラムとともに
  `QualifiedExecution.infer` に渡す。`sound` は §6 の四つの前提から、
  そのプログラムの `SafePrefix`、各段落のブロック辞書と必要な場合の集約辞書の解決を導く。
  本体は別に与える。引用からその本体を生成する過程、実行と `draw` の一致、
  Rust が同じ辞書要求を共有する変換の正しさは未証明である。
- Rust では[要求の収集](../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/quote.rs)
  と[描画の命令生成](../../crates/yu-core/src/effect/nominal/syntax/script/render.rs)が
  同じ段落分類を使う。要求を共有しても評価は省略しない。辞書の入力には構造体の識別子と
  リストの要素型を保持する。ここで扱う要素型は基本型と引数なしの名前付き型に限る。
  複数段落の境界を編集した場合は段落を再分類する。

### 受け手の関連型を共有する検査

[§6.3](../../spec/06-roles.md) の規則を、引用式の展開から独立に試せる。
以下は出力型だけを検査するため関連行を省いた純粋な role の例である。
同じ `eq` に対し、文中の出力は `span`、独立した数式の出力は `div_box` になる。
二つ目の描画先 `paper` は出力型を変えられることを示すための簡単な例で、番号を返す。
いずれも HTML や PDF の生成処理は含まない。

```yulang
role Format 'f:
    type inline
    type block
role RenderInline 'f 'x:
    where 'f: Format(inline = 'i)
    our f.render_inline: 'x -> 'i
role RenderBlock 'f 'x:
    where 'f: Format(block = 'b)
    our f.render_block: 'x -> 'b
struct span { content:str }
struct div_box { content:str }
struct html { tag:int }
struct formula { n:int }
struct theorem_ref { n:int }
impl RenderInline html formula:
    our f.render_inline x = span { content:"in " + x.n.show, }
impl RenderBlock html formula:
    our f.render_block x = div_box { content:"out " + x.n.show, }
impl RenderInline html theorem_ref:
    our f.render_inline x = span { content:"定理 " + x.n.show, }
impl Format html:
    type inline = span
    type block = div_box
our draw f x = f.render_block x
our both f x y = (f.render_inline x, f.render_inline y, f.render_block x)
my h = html { tag:0, }
my eq = formula { n:42, }
my ref1 = theorem_ref { n:1, }
say (h.render_inline eq).content
say (h.render_inline ref1).content
say (draw h eq).content
struct paper { id:int }
impl Format paper:
    type inline = str
    type block = int
impl RenderBlock paper formula:
    our p.render_block x = x.n
say (draw (paper { id:2, }) eq + 1)
```

`yulang check --types-full` と `yulang run` の結果は次の通り。

```text
draw: 'a -> 'b -> 'c where 'a: RenderBlock('b), 'a: Format(block = 'c)
both: 'a -> 'b -> 'c -> ('d, 'd, 'f) where 'a: RenderInline('b), 'a: Format(inline = 'd), 'a: RenderInline('c), 'a: RenderBlock('b), 'a: Format(block = 'f)
```

```text
in 42
定理 1
out 42
43
```

`both` では数式と定理参照の実装が異なっても、同じ受け手の `inline` は `'d` 一つになる。
二つの `RenderInline` の要求はそれぞれ残る。行内の本体が生の文字列や `div_box` を
返すと、呼び出しがなくても本体の範囲で失敗する。

- [ReceiverOutputs](../../lean/Yulang/ReceiverOutputs.lean) は型だけの親の宣言環境と
  子の辞書の宣言環境を受け取る。`lookup_exact` は妥当な親の環境で、出力の取得と
  「解決成功かつその関連型の導出があること」の同値を示す。`infer` は派生する出力を持つ
  全ての子の登録結果を検査してから `QualifiedExecution.infer` に渡す。
  `sound` は `SafePrefix`、未使用を含む登録結果の検査成功、到達する各辞書の出力が
  受け手の該当する関連型と一致することを示す。子の入力は一つまたは二つの引数なしの型構成子に限る。
  未使用の本体そのものの型安全性や、Rust がこの宣言環境を生成することまでは主張しない。
- [Rust の収集と検査](../../crates/yu-core/src/effect/nominal/syntax/script/attached/projections.rs)
  は宣言を集め、親の role と受け手で引いた表から関連型を取り出す。
  子の通常の本体検査にはこの結果を渡す。型だけの親を呼び出すコードは生成しない。
  [回帰テスト](../../crates/yu-core/tests/script_rows/receiver_outputs.rs)は別の名前の role、
  効果を持つ method、`with:`、一般化後の呼び出し、未使用の誤りを含む。
- 現在の対象は引数なしの構造体の受け手、基本型または引数なしの構造体のキーと出力、
  一つの親の一つの関連型を直接返す署名である。関数の `where` には、例えば
  `'f: RenderInline('x), 'f: Format(inline = 'i)` と明記できる。順序を入れ替えてもよい。
  対応する子の要求を伴わない親単独の制約、型引数つきの実装、二箇所を示す診断は未対応。
  `Html::render doc` という入口をどう用意するかも未決である。

### 評価の境界

```text
原稿 → 型検査・辞書の選択 → 文書値
文書値 → 描画ごとに Yulang で埋め込みを評価
       ├─ HTML 用の構造 → HTML
       └─ 印刷用の有限な構造 → Rust で配置を探索 → 位置と参照を確定 → PDF
```

検査例として、値を一つ読み出し、その読み出しを記録する埋め込みを一箇所に置く。
途中で中断も再開の複製もなく、その箇所を一度使う場合を考える。

| 操作 | 累積した読み出し回数 |
|---|---:|
| 文書値を作る | 0 |
| 印刷用に一度描画してデータを得る | 1 |
| 同じデータで改行候補を試し、用紙を変えて配置し直す | 1 |
| 元の文書値を改めて HTML 用に描画する | 2 |

読み出しの effect は描画の行に現れる。Yulang 側での一般の非停止や multi-shot 継続の動作は
[effect の仕様](../../spec/05-effects.md)に従う。組版探索が Yulang を再度呼ばないことと、
どのプログラムも各埋め込みを必ず一回だけ実行するという主張は区別する。

## ファイル末尾の原稿〔2026-12-17〕

[仕様](../../spec/yumark.md#ファイル末尾の原稿と出力手順確定)と
[二形式の例](../../examples/yumark_manuscript.yu)を参照。以前の `---` 案は
ブロック doc コメントと競合するため採用しなかった。原稿の開始行と本文は別々に
構文木に残す。引用式の閉じ記号を追加せずに物理的な末尾まで読むので、
原稿中の埋め込みと紙面の対応にはファイルのバイト範囲をそのまま使える。

[宣言](../../lib/std/yumark.yu)を使うと `our build f = f.render (manuscript::get())`
の公開型は次のようになる。

```text
'a -> ['e, manuscript 'b] 'c where 'a: Render('b, effects = 'e), 'a: Format(block = 'c)
```

ファイルごとに一つの末尾原稿を供給する。ライブラリ中の `build` は形式と原稿の型の両方を
抽象に保てる。形式の選択後に行内、枝、段落、段落列の各辞書が必要になる。
`'e` はこの描画で行う埋め込みの計算と辞書の行をまとめる位置にある。

### 試作の範囲

- [原稿の取得と描画](../../crates/yu-core/src/effect/nominal/syntax/script/manuscript.rs)では
  原稿がある実行ファイルに読み出し操作を導入する。操作の識別子を使い、より近い可視な
  handler があるときはそちらに渡す。取得結果はそのファイルの原稿を指す内部値である。
- `Format.block` の宣言があり、`Render` と `render` が未定義なら標準の署名を導入する。
  各要素の role と `blocks` は引用式と同じ。描画は呼び出し側の handler を
  引き継ぎ、埋め込みの名前は原稿の位置で解決する。実行ファイルの `impl` 内の補助関数も、
  モジュールを使う場合を含め、宣言側のスコープで探す。
- 具体的な描画要求はスクリプトの特殊化時に展開する。原稿の型を任意のデータ構造や
  handler の応答に通す一般の辞書生成、開いた行から具体的な描画の行への変換の完全な検査、
  描画中に同じ原稿を再帰的に描く処理は未対応。原稿ファイルは末尾から前の式への依存を
  持つため、現段階では以前の式の推論結果を再利用しない。
- [Lean の核](../../lean/Yulang/Manuscript.lean)は、枝と段落変換を含む描画手順の木と
  取得・描画の列を受け取る。`get` は列の残りの手順を変えず、`draw` は対応する形式の
  手順を順に追加する。`occurs` はこの列に現れる組を特徴付ける。`sound` は
  `QualifiedExecution.sound` の前提の下で、与えられた本体の `SafePrefix`、列にある
  各辞書の解決、外側の handler を通す前の各形式の行の内訳を示す。本体と列の一致、
  ソースから木への変換、Rust の特殊化と行の対応は未証明である。

### プリアンブルと章の描画

設計方針（2026-12-18）。入口では共通の描画、HTML、数式、印刷用の宣言を
標準モジュールから選ぶ。文書の順序、題名、引数による出力先の選択は著者が決める。
子は自分の末尾原稿を送る。親の本文に書いた `\embed mod child` がその送出を
受ける handler であり、その位置で親と同じ形式を用いる。各章は固有の字句環境を持つ。

章の中の値を同じ型にそろえる必要はない（2026-12-18 のユーザー決定）。
例えば章ごとの `item` が一方で `str`、他方で `int` なら、親が選んだ `html` に対して
それぞれの `RenderInline` を選ぶ。親が結合するのはその形式で描いたブロックである。
[二章で辞書を分ける検査](../../crates/yu-core/tests/yumark_chapters.rs)では文字列の
エスケープと整数の表示を照合する。任意の型の値を集めて後で型を調べる処理は要らない。

核では、各章の解決済みの描画手順の木を受け取る。親の描画手順の葉は親自身の操作か
子の参照である。参照の位置を子の木で置き換えると手順の列はその順の連結になる。
外側の段落列の結合は親の手順で一度行う。章の描画結果にもう一度段落変換を掛けない。
同じ参照が二度あれば手順も二度現れる。原稿の取得時にはこの木をたどらない。
ファイル探索、名前解決、送出から木への変換はこの核の前提である。

[標準モジュール](../../lib/std/yumark/)は、入口の単純な glob で選ぶ。
[二章の例](../../examples/yumark_book/main.yu)は印刷用と HTML を切り替える。

| 入口の宣言 | 役割 |
|---|---|
| `use std::yumark::format::*` | `Format`、`RenderInline`、`JoinInline`、`RenderBlock`、`blocks` |
| `use std::yumark::html::*` | HTML の文字列、行内テキストのエスケープ、段落、段落列 |
| `use std::yumark::math::*` | `html` 用の行内・独立数式の MathML。`html` は著者が定義することもできる |
| `use std::yumark::paper::*` | `typeset` が読む文字列の段落列。段落を含む章を結合するときは各章の全段落を順に保持する |
| `use std::yumark::typeset::*` | `math_pdf` 用の数式の箱、書体、段落、採番、参照、目次と出力 |
| `use std::yumark::article::*` | 和文の A4 版面、表題、要旨、見出し、脚注、目次、`write_article` |

各モジュールの宣言は Yulang で記述し、著者の宣言と同じ手順で辞書を作る。
読み込んだ宣言の構文木は prelude ごとに共有する。入口の `std` がローカルの
モジュールなら通常の名前解決に従う。個別名の指定や再公開、子の内部で独立に
形式を開くことは今回の対象外である。文字列の段落列を使う `paper` と、書体と位置を保持する
`typeset` では、同じ名前の描画先に与える辞書が異なる。どちらかを選ぶ。
[三章の和文論文](../../examples/yumark_article/main.yu)は `format`、`typeset`、
`article` を使う。数式の HTML も組版用の列から生成する。

[実行を伴う標準モジュール](../../crates/yu-core/src/effect/nominal/syntax/modules/bundled.rs)は
独立した字句環境で宣言を集める。`article` から開く `typeset` と入口から開く
`typeset` は同じ宣言を指し、値は章の初期化に先立って一度だけ初期化する。
`impl` 内の補助関数は宣言元で探す。構文木だけを共有し、引数や描画結果を
次の実行に持ち越さない。出力は親が明示的に原稿を渡したときに行う。従来の
`math_pdf` の数式組版、書体、ページ設計を含む検証用の原稿はそのまま残している。

### 前置・後置コマンドの引数列〔2026-12-18〕

[仕様](../../spec/yumark.md#コマンドの引数列確定実行用の文書)に従い、
[実行用の構文解析](../../crates/yu-syntax/src/yumark/grammar.rs)では、`\f` と
`[前]:f` の後ろを同じ手順で読む。丸括弧の中は従来の Yulang 式、角括弧と波括弧の中は
それぞれ行内引用とブロック引用の文法を使う。隣り合う引数は同じ親の下に順に並べる。
数式中のバックスラッシュによる埋め込みもこの経路を使う。行内数式と行内文書引数は
先読みで次の行へ進まない。doc コメントの構文は従来のままである。

波括弧の直前または直後であれば、空白とタブ、および一つまでの改行を挟める。
引数の開始記号が見つかってから間の空白と改行をコマンドに取り込む。空行や地の文に
続く場合は読む位置を動かさない。例えば、`\f{甲}` の次の行が `[乙]:g` で始まると
`[乙]` は `f` の引数になる。別の呼び出しを意図するなら `\f{甲};` で区切るか空行を置く。

[一字句だけを更新する処理](../../crates/yu-core/src/effect/nominal/syntax/surface/edit.rs)では、
改行直後の地の文を空白だけに変えたとき、引数の範囲が変わりうるので構文を解析し直す。
[回帰検査](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/front_tests.rs)で
前置・後置の両方について、原稿全体の差し替えと範囲指定の編集を調べる。

[式への変換](../../crates/yu-core/src/effect/nominal/syntax/yumark/surface.rs)では、
後置の左辺を従来どおり最初に適用する。後続の引数列は前置・後置とも同じ規則で
`CallTail` にまとめる。`\f(x) [題]` のように丸括弧と角括弧の間に空白を置くと、
`[題]` は引数列に入らない。`\f()[題]` は unit を適用した結果に文書を渡す。
文書中の操作は描画されるまで実行されない。

核では `[題]` と `{本文}` は描画先を待つ既存のラムダである。
[CommandArguments.order](../../lean/Yulang/CommandArguments.lean) は名前付き引数を
レコードにまとめる前の段階で、引数を呼び出しごとに分けても空の丸括弧に対応する unit を含めて
元の順序が保たれることを示す。`unit_boundary` は空の丸括弧が独立した呼び出しになることを示す。
構文木からの変換、既定引数を補う型の判定、処理系全体との対応はこれらの証明の範囲外である。

### 論文の既定値と目次の幅〔試作、2026-12-18〕

[論文クラス](../../lib/std/yumark/article.yu)は Yulang のライブラリとして、
本文の書体と字下げ、段落ごとの書式、既定の用紙を
[`output_with_defaults`](../../lib/std/yumark/typeset.yu) に渡す。
用紙は `opt rows` とし、通常の `output_as` は `nil` を渡す。
最終的な段落列から見出しを集めるときに、用紙指定の有無も調べる。
印刷で指定がない場合にだけクラスの設定を使う。著者は本文の先頭を明示しなくてよい。
以前の `\begin_body()` や独自の `page_setup` は引き続き有効である。

`\contents()` は `\contents(())` と同様に既定の引数を使う。
クラスの引数 `page_number_sample` が空文字列なら `auto_outline()`、
空でなければ固定幅の `outline` に渡す。指定例は `\contents(page_number_sample="888")()`。
名前付き引数と unit をまとめて `\contents(page_number_sample="888", ())` と書いても同じになる。
[unit の核](../../lean/Yulang/UnitCall.lean)は、呼び出し先の先頭の領域が解決済みなら
空の丸括弧と明示的な unit の適用順が一致することを扱う。

[ページ参照の仕様](../../spec/yumark.md#ページ参照と目次確定文書テンプレート)に従い、
印刷用の自動幅の欄にはまず「8」の幅を取る。幅は参照位置のフォント単位で比較する。
[仮の配置](../../crates/yu-core/src/typeset/pdf/mixed.rs)で判明した宛先のノンブルが
収まらない欄だけを[広げる](../../crates/yu-core/src/typeset/pdf/mixed/outline.rs)。
該当する段落の行を組み直し、本文と脚注を配置して宛先を更新する。原稿の評価、採番、
数式の箱の計算は繰り返さない。最終配置だけを位置表、リンク、描画に使う。
HTML では見出しのリンクだけを作る。

一回の再試行で少なくとも一欄が厳密に広がる。有限の原稿で出現しうるページ番号は有限で、
各欄の幅には初期値と各番号の実測幅しか現れない。したがって同じ幅の列を再訪しない。
幅が版面を超えるなど組めない場合には通常の組版エラーを返す。
自動幅があれば配置前の行の情報を一組控え、段落キャッシュには初期幅に対応する
字形と行を戻す。次の編集で番号が小さくなっても前の幅を引き継がない。

[PageSlots](../../lean/Yulang/PageSlots.lean) の `widen_progress` は宛先が存在するとき、
幅が減らず、現在の番号が入らない場合に限り増えることを示す。`stable_fits` は同じ宛先と
計測関数の下で幅が変わらなければ補完が成功し、その番号が妥当であることを示す。
反復全体の停止、フォント計測、キャッシュや Rust の実装との対応は証明範囲外である。

### 子モジュールの原稿

試作（2026-12-18）。[章を読み込む処理](../../crates/yu-core/src/effect/nominal/syntax/modules/chapters.rs)は
`\embed mod opening` の `mod` について [§2.3](../../spec/02-declarations.md) の
ファイル探索を使う。`\embed closing` は既に見えている章を参照する。いずれも
末尾原稿の行頭に置き、独立したブロックを作る。字下げとタブを許す。括弧の有無によらず `UseTree` を保持し、
閉じ括弧の欠落はその行で診断する。doc コメントと引用内の一般の呼び出しは従来どおり。

`\embed author/title::section_n` の経路は行末までで閉じる。コロン形と括弧形も含め、
`use author/title::section_n` で公開された章を開いて `\embed(section_n)` とするのと
同じ経路を使う。[回帰例](../../crates/yu-core/tests/yumark_chapters.rs)では既に
読み込んだモジュールでこれを検査する。現行の `use` の実行系は識別子の列で探索する。
別 band の取得、インストール済みの realm、版の選択をこの試作では実装していない。

子は [`chapter::emit`](../../lib/std/yumark/chapters.yu) で自分の末尾原稿を一度送る。
特殊化時に扱えるファイル直下の送出に限る。ハンドラは送出した原稿の位置を保持し、
親の描画時にその位置の字句環境と親の描画先・handler を使う。子のトップレベルの
初期化と、描画ごとに繰り返す本文の埋め込みを区別する。任意の制御フローからの送出、
複数回の送出、独自の受け取り処理を記述する機能は扱わない。

[Lean の `embed_trace`](../../lean/Yulang/Manuscript.lean) は
解決後の木について描画順を扱う。Rust のファイル読み込みと送受信は証明の範囲外である。

### 複数章の論文と再束縛の範囲〔試作、2026-12-18〕

[和文論文の計画](../plan/yumark.md)では、数式の箱、表題、目次、本文の組み立てを
通常の宣言と handler で書く。核では解決後の辞書と手順を使う。章の参照先を展開した
[描画順](../../lean/Yulang/Manuscript.lean)で段落列を一度作り、その列から見出しを
集め、採番する。参照を解決するために原稿を再評価しない。

位置はファイルとその中の UTF-8 バイト範囲の組とする。描画順と、コードに渡す入力の
順序を区別する。後者では入口と依存ファイルを読み込んだ順に一度ずつ並べる。
[rebind_files](../../lean/Yulang/ManuscriptEdits.lean) で各ファイルの固定部と
手順の形が一致するなら、新しい位置・本文・閉じた数式を入れ直した列が新しい入力と
一致することを扱う。前提には経路、ファイル境界と解決に必要な宣言の一致を含める。
ファイル探索、構文からのキーの抽出、VM の入力スロットとの対応、組版の実装は
この補題の範囲外である。

[ManuscriptSession](../../crates/yu-core/src/effect/nominal/syntax/script/document.rs)
は、毎回リンクして得た同じファイル群を検査、再利用の判定、再コンパイルに使う。
入口と各ファイルの原稿より前のバイト列、選択したパスと読み込み順、依存ライブラリ、
埋め込みの式、段落と辞書呼び出しの形を比較する。末尾原稿のない依存ファイルでは
全体を固定する。位置と本文のスロットにはファイル番号も付ける。診断用の呼び出し位置が
可変の末尾にある場合は再利用を止める。再利用時も原稿の版を差し替え、実行と参照解決、
改ページをやり直す。[照合と計測](../verification/2026-12-18-yumark-article-chapters.md)を参照。

### 実行時の引数と描画先〔2026-12-17〕

[出力を選ぶ例](../../examples/yumark_cli.yu)では、原稿の型をファイルの本文から定める。
形式名の解釈や引数が足りないときの動作は、原稿の著者が Yulang で書く。
形式を増やすときは、このファイルの分岐に描画と出力の手順を追加する。

- `yulang run FILE -- ARG...` は最初の区切り以降を UTF-8 の文字列の列として渡す。
  実行ファイル名、入力元、区切り自体は含めない。省略時は空列。
  `--` の後の空文字列、空白を含む引数、二つ目の `--` はそれぞれ一要素である。
  標準入力と `-e` でも同じ規則を使う。
- [宣言](../../lib/std/io/args.yu)の `std::io::args::get` は通常の handler でも捕捉できる。
  ホストまで届くと、native と mock-server はその実行に渡した引数を返す。
  unsupported は未提供の操作として報告する。`Script::run_with_args` では
  型検査済みの同じプログラムを異なる引数で実行できる。引数はコンパイルに渡さない。
  現在は `args` の標準宣言を読み込むとき、単一ファイルの差分推論を使わない。
- [Dispatch.sound](../../lean/Yulang/ManuscriptDispatch.lean) では、各腕の取得・描画の列を
  連結して辞書要求を検査する。`arm_exact` はその要求が腕ごとの要求の和に一致することを示す。
  任意の引数で最初に一致した腕を選ぶと、その描画に必要な辞書が解決済みで、
  描画の行の各出現は対象の葉の埋め込みか辞書の行に由来する。
  §6 の `SafePrefix` は `Manuscript.sound` と同様に別に与えた本体について成り立つ。
  引数の照合は全域関数として与える。Rust のパターン照合やホストとの対応、
  本体が選択した手順を実行することの証明は残る。

以下の外部から型を選ぶ案は設計の経緯として残す。今回の出力選択には使わない。

### 原稿の型を外の処理系が選ぶ案〔未決、2026-12-17〕

持ち主の提案（2026-12-17）は、次の操作を通じて取得する原稿の型を、
実行する処理系ごとに選べるようにするものである。今回の CLI は Yumark だけを供給する。

```text
manuscript::get: () -> [manuscript 'a] 'a
```

持ち主の説明による要点は次のとおり。

- `manuscript` を handle するプログラムは `.yu` の外で実行される。外の処理系が
  `...` 以後を読んで値を作り、`'a` に型を代入して handler を適用する。
- `'a` は本当に多相である。ファイルの中で `manuscript::get ()` の結果をどう使うかで
  `'a` に制約が付き、外の処理系が代入した型がそれに合わなければ型エラーになる。
  同じ `.yu` を、`'a` に異なる型を入れる複数の処理系にかけられる。
- 型エラーは、型を実質的に導入した箇所と一緒に示す既存の方針で報告される。
- effect を外から解決する点は `[io]` と同じ枠組みであり、新しい仕組みを要しない。
  `[io]` との違いは、操作の型引数ごと外に選ばせる点だけである。

実行ファイルの区切りは確定した。末尾の本文中にある `---` はコードに戻る印にならない。
原稿を取得するために、ファイル先頭で後続の値の初期化を待つ必要もない。
外部との境界については次の点が残る。

- [子モジュールの原稿](#子モジュールの原稿)を受け取る handler の範囲と型。
- 関数の公開型には `[manuscript 'a]` と辞書の制約が残る。ファイル全体の制約を
  外へ渡し、供給された型に対して一括で検査する API は未実装である。
- 核（[統合設計](2026-12-15-unified-inference.md) §6）での書き方。外がファイルの型
  スキームを具体化するという境界を、`[io]` の扱いと同じ言葉で書けるか。
- [位置の対応](#原稿と紙面の位置対応試作2026-12-17)で、原稿の範囲を effect の値と
  同じ経路で運べるか。

## 原稿と紙面の位置対応〔試作、2026-12-17〕

[引用の分割](../../crates/yu-core/src/effect/nominal/syntax/yumark/quote.rs)は、
本文の UTF-8 バイト範囲と埋め込みの構文木を保持する。一方、現行の印刷用の段落列は
描画後の文字列しか運ばない。そこで、ブロック引用または末尾の原稿が一つで、描画側が段落を順に
一対一で出力するときだけ使える[変換](../../crates/yu-core/examples/typeset/positions.rs)を、
`typeset --pdf` の `--ordered-map` で明示的に選べるようにした。位置を要求した場合だけ
原稿を標準 prelude の下で再解析する。描画や埋め込みを再実行しない。

| 段落の内容 | 原稿に戻る範囲 |
|---|---|
| 本文だけ | 元の本文との完全一致を検査し、字形クラスタのバイト範囲を原稿の先頭からの位置に移す |
| 単独の埋め込み | 描画された全クラスタから、その埋め込みの使用箇所へ戻る |
| 本文と埋め込みの混在 | その段落の最初の葉から最後の葉まで。文字列検索で由来を推定しない |

引用数、段落数、本文だけの段落の文字列が条件に合わないときは出力前に失敗する。
埋め込みの順番の入れ替えや同じ内容の交換は検出できない。別の版の原稿・PDF・位置表を
混ぜないこと。一般の描画では Yulang 側で出力と元の範囲の対応を運ぶ方法が必要になる。
例えば一つの値を二箇所に配置した場合や一つの埋め込みが複数の段落を作る場合を扱いたい。

[PDF の描画](../../crates/yu-core/src/typeset/pdf/draw.rs)で、行とページが確定し、
字間と段落間隔を調整した後に、同じ入力区間に属する字形をまとめる。各クラスタについて
横は送り、縦は基線からのアセント・ディセントを使う。インクの輪郭は追わない。
正の送りがある本文を対象とし、柱、ノンブル、非表示の行末空白、改行は除く。
座標は左上を原点とする pt、ページ・行・段落は 0 始まり、バイト範囲は半開区間。
観測を省いた通常の出力ではクラスタの走査と表の確保を行わない。

[SourceMap](../../lean/Yulang/SourceMap.lean) の `exact` は空でないクラスタについて、
原稿側の範囲に属することと、関係する出力バイトが存在することの同値を示す。
`reciprocal` は任意の位置表で、指定バイトから引いた結果にある位置が含まれることと、
その位置から逆引きした範囲のいずれかに指定バイトが含まれることの同値を示す。
一対一性を要求しない。§6 の推論と実行の後に使う関係であり、原稿の順序を任意の
辞書が保つこと、字形生成と座標計算、Rust 実装との同値は未証明である。

### 数式と定理を含む原稿の往復〔試作〕

`math_pdf --map --flow` は本文と数式の組版に同じ形式の位置表を付ける。
[見本のテンプレート](../verification/yumark-math-script.yu)と組版ツールの間だけで
試す方式であり、公開 role への追加は未決である。

- ツールは `Prelude::compile_with_render_sites` で描画先 `paper` の文字列項目
  `site` を明示して起動する。葉の辞書呼び出しに渡す受け手のコピーに、本文か埋め込みかと
  原稿のバイト範囲を入れる。通常のコンパイルや結合の呼び出しはこの情報を補わない。
  対象は入口の一ファイルである。別のモジュールの範囲を入口のファイルには割り当てない。
- テンプレートは描いた断片に `enter` と `leave` を付ける。断片の複製や並べ替えを経て
  最終的に配置された順に範囲を読む。本文は書記素と字形のまとまりに対応する原文を使い、
  `\$` と CRLF は原文のバイト数に戻す。本文を書き換えた結果を元の本文として扱わない。
  自動生成した見出しは呼び出し、式とその番号は式全体に対応する。入れ子では断片の定義と
  各使用箇所の両方を残す。矩形の高さは数式も含めた行の上下寸法とする。
- [ローカルのプレビュー](../../tools/census/yumark_preview.py)はクリックした位置に
  対応する最短の原稿範囲を選び、同じ範囲から描いた箇所をすべて示す。位置表、PDF、
  位置表が指す原稿には同じビルドのものを使う。生成物は紙面の画像と **原稿の全コード**
  を含むので、配布用 HTML と区別する。

§6 の核では、受け手の文字列項目に同じ型の値を入れた後の通常の辞書適用に当たる。
`SourceMap.forward_entries` は任意の出現列について、あるバイトから位置が引けることと、
その位置の出現にそのバイトを含む由来があることの同値を示す。由来を一つに限定しない。
Rust が正しい由来を渡すことや、位置の有無で利用者の描画結果が不変なことは仮定しておらず、
証明もしていない。見本の PDF の一致は回帰検査で確認する。

### Wasm で編集と組版を行う試作〔2026-12-18〕

[ローカルの画面](../../web/playground/preview/index.html)は、利用者の指定に基づき、
和文論文の原稿をブラウザ内で組版する。[再現手順と比較](../verification/2026-12-18-yumark-wasm-preview.md)を参照。
通常の Playground のビルドと公開物にはプレビュー用の書体と Wasm を含めない。

- [原稿のセッション](../../crates/yu-core/src/effect/nominal/syntax/script/document.rs)に各章と
  計算モジュールを同じ版のファイル集合として渡す。ファイル探索では通常と同じ候補を調べ、
  集合にないファイルはディスクから補わない。メモリ上のパスにはシンボリックリンクはない。
  [章の検査](../../crates/yu-core/tests/yumark_chapters.rs)で候補の重複、循環、欠落も調べる。
- [Worker](../../web/playground/preview/worker.js) ごとにコンパイル結果、段落の行分割、書体を保持する。
  組版中の編集は最新の一組だけを次に渡す。実行する版ごとに VM を起動し、再利用できるコードにも
  その版の引数を渡す。前の版の完了通知では新しい原稿の紙面や診断を更新しない。
  失敗時は直前の紙面を残し、原稿の版が違う間は紙面からの移動を止める。
- [組版](../../crates/yu-core/src/typeset/pdf/mixed.rs)の `layout_book` が字形を選択し、
  最終の改ページと参照先を決めてから、各ページの文字列、罫線、図や数式の位置を出力先に渡す。
  [画面への出力](../../crates/yu-core/examples/math_pdf/canvas.rs)はこの位置に対応する字形の輪郭を
  書体と字形番号の組ごとに一度渡す。PDF は生成しない。文字を測り直す処理はブラウザに置かない。
  [Canvas](../../web/playground/preview/paper.js) は全描画命令と紙面寸法、倍率、画素密度が同じページで
  画素を再利用する。クリックには毎回新しい原稿位置を使う。

核の計算規則は変更しない。既存のモジュール解決、描画先への辞書適用と原稿の実行を使う。
`SourceMap.forward_entries` は原稿位置の対応を扱う。ファイル集合を渡す Rust の実装、
Worker による版の選択、PDF と Canvas の画素の一致は証明の範囲に含まれない。

## 印刷用の中間表現の案

文書固有の型引数と role 辞書を消した後も、行内要素と縦に積む要素の区別、有限な参照先、
診断用の出所を保つ。入力を検査してから配置に渡す。以下は必要な能力の候補で、命令名や ABI は未定。

| 層 | 入力の例 | その段階で決めること |
|---|---|---|
| 行内 | 文字列、フォント指定、箱、伸縮する空き、分割時だけ挿入する文字 | 字形と寸法、許される改行位置 |
| 段落 | 行内列、利用可能な幅、行送り、禁則 | 行数と費用が異なる候補を必要な範囲で残す |
| ページ | 段落、分割可能な枠、脚注、図表、改ページ制約 | 各断片のページと座標、アンカーの位置 |
| 描画 | 確定した寸法、字形、線、画像、リンク、予約領域 | 数字やリンク先の補完、出力 |

組版に渡すデータは有限で、要素を展開する辺は循環しない。リンクは位置の参照であり、
相互リンクのために本文を展開し直さない。任意の Yulang 関数、再帰マクロ、外部呼び出しは
組版の命令に持ち込まない。用紙幅に応じた寸法の計算などは、利用可能な値と演算を列挙して検討する。

**停止性の境界。** 入力の有限性だけでは、分割で空ページを無限に作る処理や、浮動図を送り続ける処理を排除できない。
最初の核では一回の遷移で未配置の行を一つ以上消費する。脚注や図表を導入するときは、
有限な配置状態と次へ進む根拠を改めて示す。解が存在しないこと、入力が不正なこと、
計算資源を使い切ったことを区別する。共有した部分木を毎回展開する場合の計算量も別に検査する。

## 原稿中の作図

[作図例](../../examples/yumark_drawing.yu)では、`\drawing({ … })` が一つの埋め込みになる。
`drawing` は計算引数で `canvas` の捕捉を許し、`collect` は各操作の継続を再び
同じ handler の下に置く。継続の結果の先頭に現在の断片を付けて、追加順を保つ。
`node` が返す点を同じブロック内で他の呼び出しに渡せる。
`shape` の値を作る操作と、`draw` で図に追加する操作は別である。

§6 の核に対応させると、引数の文列は局所束縛と操作の呼び出し、
作図は shallow handler と再設置、図の埋め込みは通常の描画辞書の要求になる。
この例で `canvas` を捕捉するのは `drawing` 側で、図の値を受け取る
`RenderBlock` と `RenderInline` の実装はともに純粋である。
この対応は設計上の説明で、Rust の実行と §6 との同値は未証明である。

試作では `draw` が図形を SVG 断片に変換し、`canvas::put` に文字列を渡す。
頂点と辺の文字は XML 用にエスケープする。固定の座標系、同じ半径の円、水平と垂直の矢印だけを扱う。
出力先に依存しない図形列、数式の寸法を使う相対配置、PDF への描画は今後の課題である。
[照合](../../tools/census/yumark_drawing.py)では、同じ作図式を事前に束縛する場合と
直接埋め込む場合の SVG、段落中と段落間の表示、誤った引数や座標の診断を検査する。

## 文書内の束縛と数式

[実行例](../../examples/yumark_math.yu)の `\my norm x = …;` は局所関数である。
位置を保ったまま通常の束縛に変換し、原稿を段落と定義の列に分ける。
先行する定義を環境に加えながら型を検査する。描画時にはその都度局所環境を用意する。
`manuscript::get()` だけなら定義の右辺は実行しない。段落の数で `blocks` の要否が決まる。

数式の解析結果は定数部分と式を元の順に並べた列になる。型推論は各式に `math` を要求し、
それぞれの計算の行を集める。実行時には同じ列を使って各式を一度ずつ評価する。式の個数に
かかわらず、外側の文書が求めるのは一つの `math` に対する描画である。上下の添字を
逆順に書いても評価順を変えない。別行の表では等号などの直前に `&` を置く。
ブラウザによって `columnalign` を使わない場合があるため、セルにも左右の揃えを指定する。

初版の [math](../../lib/std/math.yu) は MathML の断片を文字列で保持する。
数式リテラル内の文字は XML 用にエスケープする。`mathml` を手で組み立てる場合には、
作者がその内容を保証する。外側の `math` 要素と表示形式は原稿側の辞書が決める。
対応する記法には添字、分数、平方根、行列、絶対値、`lr`、総和、ギリシャ文字の一部がある。
Typst の全記法、ラベル登録、印刷用の字形と寸法、PDF 出力はこの試作の範囲外である。

§6 の核では局所定義を束縛、数式を値の構築、描画を辞書の適用として扱う。
[ManuscriptBindings](../../lean/Yulang/ManuscriptBindings.lean) は解決済みの列に
辞書を要求しない評価ステップを加える。`compound_demand` は任意個の埋め込みに対して
描画要求が一つであることを示す。`sound` は与えた再帰プログラムについて `SafePrefix` を、
列について要求の解決と外側の handler を通す前の行の内訳を示す。
ソースから列への変換、スコープの実装、渡したプログラムがこの列を実行すること、
MathML の見た目は証明していない。

### 一つの分数から HTML と PDF を作る案（未決、2026-12-17）

[三通りの描画を比べる見本](../verification/yumark-math-layout.html)はブラウザで開ける。
対象は `(x+1)/2` 一式に限る。現行の `mathml: str` からこの案への移行も、
以下の HTML の出力方針もまだ決定していない。

1. 描画ごとに埋め込みを評価して、分数、分子の列、分母の数を表す有限の木を得る。
   各節には原稿の範囲を対応させる。式のマクロ呼び出し箇所と展開結果を区別する。
   この木から MathML を作れる。行の幅が変わってもマクロを呼び直さない。
2. 字号と行内・別行の指定を子に伝え、子から順に字形と寸法を求める。
   分数線の中心を数式軸に置く。分子の下端と線、線と分母の上端がそれぞれの最小距離を
   満たすように、フォント指定の移動量を必要な分だけ増やす。幅の広い子に合わせて両方を中央に置く。
   [OpenType MATH](https://learn.microsoft.com/en-us/typography/opentype/spec/math) は軸の高さ、線の太さ、
   移動量、最小距離などを与える。最終的な配置は組版器が計算する。
3. 段落には幅、ベースラインから上下の寸法、内部の描画命令と位置を渡す。最初の行内式は
   中で折り返さない一要素として扱う案である。現状の固定行高で収まらない場合は、
   行高の可変化と改ページの評価を別途検討する。紙幅だけが変わったら、
   同じスタイルの数式の計測結果を使い、段落の折り返しからやり直せる。
4. PDF には配置した字形と罫線を描く。HTML では [MathML](https://www.w3.org/TR/mathml-core/) を
   そのまま表示する方法と、同じ配置結果を HTML/CSS や SVG に渡す方法を比較する。
   座標を共用する場合はフォントの一致が必要になる。見本の数値は Asana Math から採った。
   フォント本体は配布していない。左右の余白と演算子の前後の空きは試作の値である。

見た目を別に描く場合、見本は読み上げ用の MathML を視覚的にだけ隠し、
見た目側には `aria-hidden="true"` を付ける。`display:none` で隠すと支援技術にも
届かなくなる（[W3C の非表示の解説](https://www.w3.org/WAI/WCAG22/Techniques/css/C7)）。
SVG では文字を読み順に一つの `text` 要素に置く
（[SVG 2 の文字選択](https://www.w3.org/TR/SVG2/text.html#TextSelection)）。

Chromium の DOM で各表示を範囲選択すると、HTML/CSS と SVG はともに `𝑥+12` となった。
分数線を含む形で取り出すため、別に原稿と MathML を選択できるようにした。
文字サイズ 28、52、64 px の行内と別行で、両形式の外枠の幅と高さを照合した。
ブラウザ間の差、ポインタでの部分選択、読み上げ、PDF への出力はこの検査に含まない。

### Yulang の関数で分数とアクセントを組む試作（未決、2026-12-17）

[実行例](../verification/yumark-math-box.yu)の初版（`a31453bd9`）では、著者が定義した `formula` を
`RenderBlock html formula` で描く。末尾の原稿に `\ratio;` と `\widehat(ratio)` を置いた。
二つ目の式では、子を組んだ結果を引数に取り、子の幅に合わせて二本の線を加える。
帽子の形や位置を変えても、SVG 側は文字と線分の位置を受け取るだけでよい。

```sh
src=notes/verification/yumark-math-box.yu
yulang check --types-full "$src"
yulang test "$src"
yulang run --host native "$src" > /tmp/yumark-math-box.html
```

`6e1eb9f34` の CLI で型検査と実行、テストモードの 5 項目が成功した。
単位は 1/1000 em。左右の余白を足した分数の幅は 2310、上は 1419、下は 713。
帽子を付けると上だけが 1739 になる。元の分数を分子と分母に使うと、標準の移動量では
分数線に近すぎるため、上と下をそれぞれ 2568、2016 まで広げる。
この検算では全段で同じ字号を使う。Chromium の幅 780 px の画面で二つの分数線の
縦位置の差は 0.001 CSS ピクセル未満だった。SVG の文字を DOM で範囲選択すると、
どちらも `𝑥+12` が得られた。読み上げは未検査。

**実装の候補。** [SATySFi の標準ライブラリ](https://github.com/gfngfn/SATySFi/blob/master/lib-satysfi/dist/packages/math.satyh)
や [部分式を測って帽子を描く例](https://zenn.dev/toga/articles/9d566e93edfb4f95bb50)を参考に、
著者にも標準の分数と同じ計測・配置の手段を公開する。
[TeX の分数処理](https://github.com/TeX-Live/texlive-source/blob/trunk/texk/web2c/tex.web#L13363)
に相当する上下の移動量の計算も、この例では Yulang で書いた。

| 段階 | 受け持つ計算 |
|---|---|
| Yulang の描画 | 原稿の埋め込みを順に評価し、式の構造と原稿の範囲を保持する。採番などもここで処理する。 |
| Rust の計測 | 明示したフォントとスタイルから字形、送り幅、輪郭の範囲、数式用定数、伸縮用の字形候補を得る。 |
| Yulang の組み方 | 子のスタイルを選び、計測済みの子を並べ、必要な罫線や記号を加え、親の寸法と相対位置を返す。 |
| Rust の段落・ページ組版 | 計測済みの有限な候補から選ぶ。決まった座標に従って字形や線を出力する。 |

組み方を Yulang の通常の関数として書ける範囲は、段落やページの探索を始める前までとする案である。
純粋な関数でも停止は保証されない。探索へは子の配置と寸法が決まった有限のデータを渡す。
行内用と別行用で違う結果が必要なら、まず必要なスタイルで一度ずつ組み、組み直しで
原稿の effect を繰り返さない。計測結果を再利用するときは、子の同一性のほかにフォント、
字号、スタイル、組み方とその入力も区別する。任意の行幅で関数を再実行する方式は保留する。

### フォント選択と計測の分離（提案・検算、2026-12-17）

持ち主の提案を受け、[同じ実行例](../verification/yumark-math-box.yu)で
フォント選択を読み取り専用の effect にした。公開 API は未決。
選択の有効範囲は原稿の計算に沿い、箱の寿命とは独立する。

```yu
act typography:
    our current: () -> int
my with_font (a: [typography] _) slot = catch a:
    typography::current(), k -> with_font (k slot) slot
    x -> x
```

- `selection` の推論型は `() -> [typography] (int, int, int)`。
  外側で読み、内側だけ別の設定で読み、再び外側で読む。shallow handler なので
  `k slot` を再び包む。結果は `(0,1,0)` となる。
- ここでの整数は一回の実行で不変な二つの表の添字である。
  選択を済ませた後、Yulang の `build` が表を引き、分数やアクセントを組む。
  字形の印にも選んだ添字を残す。SVG 出力と改ページの探索では設定を読み直さない。
- 試した CLI では `current` が独自の構造体を直接返す署名で `Unsupported(TypeExpression)`、
  `with_font (build()) 0` で `build` 内から読み `formula` を返す形で
  `Unsupported(MlArgument)` になった。今回通したのは選択の結果を先に取り出す形までである。

[計測例](../../crates/yu-core/examples/math_metrics.rs)は
指定したファイルの先頭の face から別行用の定数六個と `𝑥+12` の各字の送り幅、上、下を読む。
上と下は基線からの距離で、字形が片側に収まるときは反対側を 0 とする。
単位は 1/1000 em で、ちょうど半分は絶対値を大きくする向きに丸める。
以下はリポジトリ直下での実行例。引数を省いたときの検算値も同じ二書体から採った。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_metrics
probe=${CARGO_TARGET_DIR:-target}/debug/examples/math_metrics
asana=$("$probe" /usr/share/fonts/opentype/asana-math/Asana-Math.otf) || exit 1
stix=$("$probe" /usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf) || exit 1
src=notes/verification/yumark-math-box.yu
yulang run --host native "$src" -- $asana $stix > /tmp/measured.html
yulang run --host native "$src" > /tmp/fixture.html
cmp /tmp/measured.html /tmp/fixture.html
```

| 出現順 | 箱 | 幅 | 上 | 下 | 分数線の太さ |
|---|---|---:|---:|---:|---:|
| 1 | Asana Math | 2310 | 1419 | 713 | 70 |
| 2 | STIX Two Math | 2418 | 1279 | 640 | 68 |
| 3 | Asana Math に帽子を追加 | 2310 | 1739 | 713 | 70 |

`a31453bd9` の CLI で更新後の例を型検査し、テストモードで 12 項目が通った。
実測と検算値からの HTML はバイト単位で一致した。二番目の表の数式軸を 258 から 260 に
変更すると、HTML で変化したのは中央の分数線の開始位置（−258 から −260）だけだった。
IPAex 明朝を指定した場合は MATH 定数がないため計測段階で停止した。

`place` は子の前後に移動量とその逆を加える。SVG 出力で移動量を累積し、各文字と線の
座標を一度ずつ求める。隣の箱へ変位が漏れないことを、直接座標を与えた SVG と比較する。
リストの連結コストや部分木の共有は未計測。参照と変位による木の実装は今後の課題。

差分計算では選択を読む段階と、その結果に基づく計測を分ける案がある。
例えば外側の本文フォントだけを替えても、内側で書体を指定した数式には同じ計測値を使える。
計測を実行間で共有する場合、添字や書体名だけでは同名のファイル差し替えを識別できない。
ファイルの内容、face 番号、可変軸、字号、スタイル、字形に影響する指定を区別し、
箱の再利用には組み方と子の結果も照合する。任意の handler の実行を省略する規則は設けていない。

**範囲。** 実行例は二書体を固定し、ブラウザ側でも同じ書体が利用できることを前提とする。
単字の計測に限り、字形置換、可変軸の指定、フォント埋め込みは扱わない。
`math` は MathML 断片で、著者定義の `formula` に併せて持たせる。
`$…$` からの自動変換、PDF への受け渡しは未実装。

§6 では既存の操作要求、shallow handler の再設置、関数適用、構造体、リスト、
描画辞書の要求に対応する。フォントファイルを読むのは独立した Rust の実行例である。
検算は型推論器や Lean の対象を広げていない。将来計測をプリミティブとして追加するときには、
返す値の型と失敗時の扱いを別途定める必要がある。

### 共有した箱を数式の PDF に出す（試作、2026-12-17）

[原稿と組版関数](../verification/yumark-math-pdf.yu)、
[Rust の実行例](../../crates/yu-core/examples/math_pdf/main.rs)、
[検算](../../tools/census/yumark_math_pdf.py)を参照。独立した一枚の校正紙である。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
a=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
b=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
"$bin" notes/verification/yumark-math-pdf.yu /tmp/math.pdf '𝑥+12' "$a" "$b"
python3 -B tools/census/yumark_math_pdf.py "$bin" "$a" "$b"
```

Rust は指定された各フォントで指定文字を計測し、同じバイト列から PDF 用のフォントを作る。
[計測表](../../crates/yu-core/examples/math_pdf/measure.rs)は各 face の構築中に
同じ文字の検索を一度にまとめ、実行中は字形 ID と送り幅を保持する。
Yulang には `args::get()` で文字列と各表の数値を渡す。標準のスクリプトを一度実行し、
描画用の標準出力をメモリで受ける。ファイルやフォント名を Yulang ソースに差し込まない。
標準の native ホストで実行するので、自分で実行できる原稿を指定する。

原稿の先頭の二つの `\my` が二書体の箱を一つずつ作る。
`typography::current()` は `ratio` の中で読み、`with_font` が返した箱を他の場所でも使う。
`frac` と `widehat` の形、寸法、子の位置はすべて Yulang で決める。
`drawing::store` の handler は節を一回出力して番号を返す。
`RenderBlock paper figure` がその番号を原稿の座標に置く命令を作る。
[Rust 側](../../crates/yu-core/examples/math_pdf/scene.rs)が読む命令は次の四つに限る。

| 命令 | 意味 |
|---|---|
| `glyph f i` | 書体 f の計測表の字形 i を一つ描く葉 |
| `stroke dx dy w` | 原点から (dx,dy) まで幅 w の線を引く葉 |
| `pair l x y r u v` | 既存の子 l と r を相対位置 (x,y)、(u,v) に順に置く節 |
| `put id x y` | 既存の節を用紙の左上から (x,y) に置く。節は増えない |

節を登録順に 0 から番号付けし、前方参照と自己参照を拒否する。
節の記憶量は登録数に比例する。共有した子の複製回数は登録時の葉数の加算だけで求める。
校正紙では展開後の合計が 100 万個を超えたら走査前に拒否する。
描画は明示的なスタックで左から行い、時間は出現数、追加の作業領域は深さに比例する。
これは描画命令の走査についての評価で、Yulang の推論・実行や PDF の圧縮を含まない。

A5、36 pt、整数 1/1000 em の見本で 32 節、字形 32 個と線 14 本を確認した。
MuPDF で書体ごとの文字数、文字列、帽子の下の分数の平行移動、分数線の太さを検査し、
二度の PDF が一致した。計測表の文字順を変えると原稿で拒否される。
書体ごとの測定値は前項と同じ。キャッシュの寿命は一回の実行まで。
公開の計測 API、動的な文字追加、字号の混在、本文との行分割、数式構文からの
自動変換は対象外。数式を handler の下で合成するときの
[未対応例](../handoff/yumark-handler-math.md)も残る。

**証明範囲。** §6 では通常の関数、辞書の解決、計算引数、shallow handler と
その再設置、構造体の返却を使う。言語の拡張はない。
[BoxPlacement.visit_eq](../../lean/Yulang/BoxPlacement.lean) は、参照を木に展開した後の
任意の配置列について、移動を各葉に適用する定義と、相対座標をスタックで累積する計算で
印の種類・順序・絶対座標が一致することを示す。印の型も任意である。
番号付けの実装、Rust との対応、フォントの正しさ、浮動小数点や PDF への変換は
主張に含めない。§6 本体の未対応範囲に変化はない。

### 引用した数式を Yulang で箱に変換する（試作、2026-12-17）

持ち主の決定により、今回は既存の `math {mathml:str}` を維持し、標準の数式引用が
出力する MathML の一部を [Yulang の関数](../verification/yumark-math-script.yu)で組む。
対応しない要素は診断する。文法と HTML の描画経路は変えていない。

```yu
...
\my square x = '$\x;^2$;

$x^2$

$sqrt(x)$

$sqrt(square(x)+1)$

$(x_1+x_2)/2$
```

各段落が単独の式なので `RenderBlock paper math` に届く。描画辞書は別行の数式を順に返し、
`sheet` が各式に `layout: math -> [drawing] box` を適用する。
この順序なら、文書内の関数も通常の Yulang の呼び出しとして先に評価される。
`square(x)` を直接 `x^2` に置き換えても、Asana Math で PDF のバイト列が一致した。
[計算引数の下での数式埋め込み](../handoff/yumark-handler-math.md)の問題を一般に解いたわけではない。

- `layout` は開いた要素をスタックで管理し、`mrow` の兄弟を到着順に結合する。
  `mi`、`mn`、`mo`、`msup`、`msub`、`msqrt`、`mfrac` に対応する。
  標準出力形のうち、属性のない要素と直接記された文字を扱う。汎用 XML の読み込み、
  実体参照の復号は未対応。行列では `mtable`、`mtr`、`mtd` を読む。`msubsup` と上付き先行の対は同じ基底を使う。
- 上下添字の子を読むときに字号を下げ、二段目以降は最小の指定字号を維持する。
  上付きは、標準の上げ幅、文字の下端の最低位置、親の上端からの最大下がり幅の
  三条件を満たす最小の上げ幅を使う。右に置く添字には[角ごとの補正](#添字の角の補正と伸縮部品の検算)を使う。
- 根号の下に入れる式の高さと深さに、上の隙間と罫線の厚さを加える。
  用意された根号のうち、必要な高さを満たす先頭のものを使う。最大候補でも足りない場合は
  伸縮部品から合成する。書体ごとの選択は下表のようになった。

| 書体 | 基本字号 | 添字 | 二段目 | √x と √(x²+1) の根号 |
|---|---:|---:|---:|---|
| Asana Math | 36 pt | 26.28 pt | 21.6 pt | ともに基本字形 |
| STIX Two Math | 36 pt | 25.2 pt | 19.8 pt | ともに基本字形 |

`math_pdf --layout` は書体一つを使う実験用の入口である。文字集合の順に計測し、
従来の六定数に続けて、添字の倍率二つ、上付きと後ろの空きの四定数、根号の三定数、
下付きの三定数、字形の計測値の開始位置と次の書体の開始位置を渡す。位置は書体の先頭から数える。
添字 20 から通常の分数の上下の移動と隙間、通常の根号の隙間、狭い上付きの上げ幅、
上下添字の最小間隔と上付き下端の制限を渡す。添字 28 は別行の演算子の最小高、
29〜32 は上限と下限の最小の隙間と基線距離、33 は接続部の最小重なりである。
34 から元の文字ごとに縦の伸縮情報の位置を渡す。0 は情報なしを表す。
各情報は字形番号三つで候補と部品の二つの半開区間を表し、下から順に部品ごとの
下の接続長、上の接続長、送り、反復の可否が続く。角の補正表を挟み、最後に全字形の送り、上、下、斜体補正の四つ組を置く。
旧版の計測表を読む原稿はヘッダーを更新する。基本の六定数を使う入口は従来通り。
倍率と `sized f i size` の字号は基準字号を
1000 とする。文字集合を手動で指定する必要があり、一文字の英小文字には数式用の
斜体を指定する。印刷用の自動選字や複数書体へのフォールバックは未実装。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
a=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
b=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
"$bin" --layout notes/verification/yumark-math-script.yu /tmp/scripts.pdf '𝑥+12√' "$a"
python3 -B tools/census/yumark_math_pdf.py "$bin" "$a" "$b"
```

**証明範囲。** [BoxPlacement](../../lean/Yulang/BoxPlacement.lean) の
`exponent_clearance` は上記三条件と最小性を、`radical_clearance` は候補の寸法が
足りるという前提の下で根号と上線の上端を合わせたときの隙間と深さを示す。
いずれも整数座標の定理である。字形の決定、罫線の中心の丸め、PDF の座標は含まない。
§6 の核では既存の構造体、リスト、局所参照、辞書と操作要求を使う。MathML の変換や
Rust との対応を統合定理の新たな証明範囲には数えていない。

## 和文と数式を同じ行に置く

2026-12-17 の[混植の決定](../../spec/yumark.md#和文と数式の混植確定横書き一段)を
`math_pdf --flow` で試す。A5、本文 11 pt、標準の行送り 19 pt、最小の空き 2 pt は
この見本の設定である。本文と数式の書体を別々に指定する。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
a=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
j=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > /tmp/paper.yu
cat notes/verification/yumark-japanese.yum >> /tmp/paper.yu
"$bin" --flow /tmp/paper.yu /tmp/paper.pdf '𝑥𝑦+−=0123456789√()' "$a" "$j"
python3 -B tools/census/yumark_mixed_pdf.py "$bin" "$a" "$j"
```

[原稿の断片](../verification/yumark-japanese.yum)は上の手順で `...` 以降を差し替えるための
テキストである。文書の評価は一度だけ行う。`RenderInline` と `JoinInline` は本文と式を
出現順に保ち、`RenderBlock` が段落と単独の式を区別する。Yulang の `article` は
`paragraph`、`text`、`newline` と、組み上げた箱の番号・幅・上・下を記した
`inline` または `display` を出力する。別行の箱は見本では中央に置く。

[Rust の組版](../../crates/yu-core/src/typeset/pdf/mixed.rs)では、改行候補の計算に限って
箱の位置に U+FFFC を入れ、挿入した位置を別途記録する。箱の幅は本文のフォント単位に
切り上げる。境界の空きは右側の区間の開始位置に加算するため、その区間から行が始まれば
差し引かれる。描画時も同じ行に残った境界だけ左の送りに足す。

行を決めてから本文と各箱の上下寸法の最大値をそれぞれ 0.001 pt 単位に切り上げる。
文書全体で基線位置を累積し、あるページの占有高を「先頭行の上 ＋ 末尾と先頭の基線の差
＋ 末尾行の下」で求める。改ページ候補一つにつき定数時間で済む。
試作では固定行版の分割制約と同点時の順序を引き継ぎ、ページ数の次に余った高さの二乗和を
比べる。同時最適化と重み付きの評価はこの入口にはまだない。
文書内参照と原稿への逆引きは後述の見本で試せる。

[座標の検査](../../tools/census/yumark_mixed_pdf.py)では MuPDF で字形位置を読み直す。
11 pt の本文で `式$x$を` の両側は 2.75 pt、括弧や句点との間は追加なしとなった。
行内分数に添字用の字号を使うと、二重の分数を含む 14 行は一ページに収まる。
検査を 28 行に拡げると 14 行ずつに分かれ、各ページの基線間隔は 32.184 pt となる。

[BoxPlacement](../../lean/Yulang/BoxPlacement.lean) の `span_minimal` は、固定した行の並びで
各境界の下・上の寸法を任意に取り、標準の行送りと最小の空きを守る最短の基線間距離の和を示す。
`boundary_width` は境界の空きの加算と相殺についての自然数の等式である。
§6 では既存の辞書、構造体、リストと操作要求を使う。改ページの最適性、PDF の描画、
Rust 実装との対応はこの二定理の範囲に含めない。

## 描画時に書体と字号を読む（試作、2026-12-17）

持ち主の提案に基づき、[混植用の原稿](../verification/yumark-math-script.yu)で
読み取り専用の `typography` を使う。[見本](../verification/yumark-fonts.yum)の抜粋を示す。

```yu
\my strong (d: _ -> [typography] _) = with_body (fragment d) 1;
\my accent (d: _ -> [typography] _) = with_size (with_math (fragment d) 1) 16;

本文の\strong('[一部])をゴシック体にする。

元の$x^2$と\accent('[$x^2$])を比べる。

\accent('{$sqrt(3^2+4^2)=5$})
```

`fragment` は行内またはブロックの引用を `paper` で描く。外側の `with_style` は
`typography::read()` に本文書体、数式書体、字号、太字・斜体の指定、色、段落設定を組にして返し、再開時にも自分を設置する。
見本では本文と数式の書体を独立に選び、同じ範囲の字号は共通とした。式だけを包めば
式だけの字号も変更できる。`with_body`、`with_math`、`with_size` は外側から読み取った
設定のうち一つを替えた範囲を作る。操作の戻り型に独自の `style` を直接使うと
現行の CLI で `Unsupported(TypeExpression)` になるため、`current` が組から構成する。

- 受け取った文書の潜在行の `[typography]` は内側で捕捉する許可を表す。
  `\my protected d = with_size (fragment d) 16;` のように省くと、外から渡した文書の
  読み取りは保護され、外側の 11 pt が使われる。
- 本文と式の描画辞書は有効な設定を葉ごとに記録する。すでに描いた `phrase` と `rows` を
  埋め込む辞書は設定を読み直さない。改行や改ページの探索でも著者の計算を再実行しない。
- 書体の番号は本文用と数式用で別々に 0 から数える。`--body` と `--math` はそれぞれ
  次の書体を登録する。指定した数式用の全書体に、指定した記号一式が必要である。
  各表の末尾は伸縮用の候補と部品の数により異なるので、Yulang 側で各表の開始位置を一度求める。
  計測と字形命令に同じ番号を使う。例えば上付きは STIX Two Math の 16 pt で 11.2 pt、
  Asana Math の 11 pt で 8.03 pt になった。
- `--flow` の `style 本文書体番号 字号` は次の変更までの本文・箱に適用する。字号は
  見本では正の整数 pt。Rust は書体別に字形列を再利用し、各部分の累積送り幅を基本の
  本文書体の単位に丸める。行の上下には基本の本文寸法に加えて実際の各書体・字号と
  箱の寸法を反映する。柱・ノンブルは基本書体のままとする。
- 異なる字号での空きは試作の比較項目であり、公開仕様は未決。
  原稿の `spacing body smaller` で、1/4 字は隣り合う本文の字号、和文どうしの詰めと
  字間の上限は小さい方の字号を使う。前者を `math` または `base` にすると式または
  基本字号を使う。後者を `separate` にすると異なる字号の間を調整しない。
  字間ごとの上限が異なる行では、小さい上限に達した箇所を除いて残りを均等に配る。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
a=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
b=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
j=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
k=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > /tmp/fonts.yu
cat notes/verification/yumark-fonts.yum >> /tmp/fonts.yu
"$bin" --flow /tmp/fonts.yu /tmp/fonts.pdf '𝑥𝑦+−=0123456789√()' "$a" "$j" --math "$b" --body "$k"
python3 -B tools/census/yumark_fonts.py "$bin" "$a" "$j" "$b" "$k"
```

§6 では通常の操作要求、関数引数の保護、shallow handler、関連行を持つ辞書を使う。
[BoxPlacement.Scoped.visit_freeze](../../lean/Yulang/BoxPlacement.lean) は、読み取りと局所変更を
関数で表した任意の木について、先に環境を各葉で確定してから配置する場合と、配置順に
その場の環境を読む場合で、位置と値の列が一致することを示す。任意の後続の配置を含む。
この補題は操作からこの木への変換、書体の計測、Rust の実装を仮定なしに結ぶものではない。
[PDF の検査](../../tools/census/yumark_fonts.py)は別途実行する。

## 色と段落を原稿で指定する

2026-12-17 の[混植の決定](../../spec/yumark.md#混植の色書体と段落指定確定横書き一段)を
`--flow` で検算する。以下の API と命令形式はこの試作のもの。[三平方の定理の原稿](../verification/yumark-geometry.yum)
では、和文の太字をゴシックに、欧文を STIX Two Text の四書体に割り当てた。

```yu
\my book = faces(0,heavy=1);
\my teal = rgb {red:0,green:112,blue:109};
\my body = para {align:"justify",indent:11,before:5};
\my strong (d: _ -> [typography] _) = bold (fragment d);
\my line (d: _ -> [typography] _) = paragraph (with_family (fragment d) book) body;

\line('{中央にも\strong('[正方形])が現れる。})
```

- `faces` の位置引数は標準の書体番号、名前付き引数 `heavy`、`slanted`、`both` は
  太字、斜体、太字斜体の番号。指定がないときは内部で負数を保持する。二つの指定は独立で、
  `bold` と `italic` を重ねると `both` を引く。数式は従来どおり独自の MATH 表を使う。
- `color` は文字、数式の字形、分数線と根号の上線に共通の RGB を与える。
  `ink R G B` の各成分は 0 から 255。色の変更点だけを段落内の UTF-8 バイト位置で保つ。
  字形列ができてからクラスタ境界を調べ、色の切り替えは描画時に行う。
  カーニングと合字を維持し、合字内の境界は既存のリンクと同じ判定で拒否する。
  診断は描画済み段落の番号（1 始まり）とバイト位置（0 始まり）を示す。式は U+FFFC 一つとして数える。
- `paragraph` は結果の型を `rows` と指定する。`fragment` が `phrase` を返す行内引用では
  この制約を満たさない。段落にする箇所は `'{…}` の引用で囲む。
  `block ALIGN INDENT BEFORE` の単位は整数 pt。`auto` は本文を両端揃え、別行式を中央にする。
  `left`、`center`、`right` では自然幅を使い、`justify` では既存の和文の字間調整を使う。
  字下げ分を先頭行の左側に確保し、その残り幅を改行の評価と揃えの両方に使う。
  段落前の空きは通常の行送りに加える。改ページではページ先頭行の累積基線を引くので、
  その行の前の空きはページの費用にも描画位置にも残らない。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
a=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
j=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
k=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
l=/usr/share/fonts/opentype/stix/STIXTwoText
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > /tmp/geometry.yu
cat notes/verification/yumark-geometry.yum >> /tmp/geometry.yu
"$bin" --flow /tmp/geometry.yu /tmp/geometry.pdf '𝑥𝑦𝑎𝑏𝑐+−=0123456789√()' "$a" "$j" \
  --body "$k" --body "$l-Regular.otf" --body "$l-Bold.otf" \
  --body "$l-Italic.otf" --body "$l-BoldItalic.otf"
python3 -B tools/census/yumark_ink.py "$bin" "$a" "$j" "$k" "$l" /usr/share/fonts/truetype/dejavu/DejaVuSans.ttf
```

§6 の核では既存の計算引数と handler、組、レコード、辞書、戻り値の型検査を使う。
[BoxPlacement](../../lean/Yulang/BoxPlacement.lean) の `Scoped.recolor_positions` は
確定した箱の木で各葉に関数を適用しても、位置と順序を保ったまま配置結果に同じ関数を
適用することに等しいと示す。`page_start` は任意の後続行送りの列でページ先頭の空きが
差し引かれることを示す。字形の選択、改行や改ページの探索、Rust と Lean の対応は
この二補題の範囲外である。[座標と色の検算](../../tools/census/yumark_ink.py)は別途行う。

## 式番号と前方参照

[ラベルの規則](../../spec/yumark.md#数式のラベルと採番確定)では、式番号を
明示的に区切った数式の行に対応させる。式番号は本文を組む前に決められる。
例えば 9 から 10 に変わるときは、参照に使う文字列を決めてから行幅を測れる。
下記のページ参照では、ページを割り付けるまで参照先の番号が分からない。

### 三行の検算

[実行例](../verification/yumark-equation-labels.yu)は、先に作った参照と同じ二つのラベル値を
二回の描画に渡す。各回の `numbered` が最初の番号を受け取り、各行で継続を再び同じ
handler の下に置く。ラベルのない行でも `unmarked` を呼ぶので、テンプレート側で
全行採番に切り替えられる。各行に残した名前と番号で描画後に参照を引く。

```sh
yulang test notes/verification/yumark-equation-labels.yu
yulang run notes/verification/yumark-equation-labels.yu
```

```text
(1, 0, 2, 2)
(1, 2, 3, 3)
first at 1 and 3
```

先頭の三項は各行の番号、最後の一項は前方参照の結果である。0 はこの検算だけで使う
「番号なし」の印。最後の例では同じラベル値を二か所に置いた。診断に使う位置は
印刷する番号とは別に保持する。この例では三行のうち両端だけを照合し、原稿上の位置の
代わりに行の通し番号を使い、重複の報告を文字列で返す。

### 実装と証明の境界

§6 の核では、ラベル値の構築はデータの構築、採番と登録は描画辞書の effect 行に現れる
操作、テンプレートはそれらを捕捉する shallow handler に対応する。描画後に残すのは
参照名、対象、出所を含む有限のデータである。組版の探索に継続を持ち込まない。
上の検算は既存の Yulang だけを使う。数式のパーサー、任意個の参照を解決する登録表、
実際の HTML と PDF へのリンク出力、§6 との対応証明は含まない。

### 著者が定義する環境と PDF の相互参照

[印刷用の Yulang プログラム](../verification/yumark-math-script.yu)の `statement` は、
種類、見出し、登録名、描画した本文を受け取る。標準の定理は次の関数である。

```yulang
my theorem {ref = ""} (d:_ -> [typography] _) = statement "theorem" "定理" ref (fragment d)
```

[幾何学ノートの原稿](../verification/yumark-references.yum)では、著者が
`\my lemma` を定義した。本文を先に `fragment d` で描き、その後で `statement` だけを
色、書体、太字の handler で囲む。補題の見出しだけが青緑のゴシックになる。
`cite "lemma" "square"` にもその見出しの文字列「補題1」が入る。
`numbered` は定理と補題に同じカウンタを使い、次の定理を「定理2」とする。
この関数の `numbering::statement family` の腕を替えれば種類ごとに番号列を分けられる。
式のカウンタは独立である。`number_all` を `true` にすれば無印の式も数える。

1. `article` が完成した段落列を一度たどり、見出しと式の出現順に番号を求める。
   式の中では `label` が返す印を行から取り除き、本文の箱と番号を別々に渡す。
   `write_table` が読むのは Yumark が出力する一行一列または二列の位置合わせである。
   二列では左右の最大幅をそれぞれ求め、共通の位置で接するように箱を組む。
2. Rust の [登録表](../../crates/yu-core/examples/math_pdf/scene/references.rs)は描画ごとに
   `anchor` に続く `heading` または `tag` の文字列を記録する。`ref` を引くのは全件の登録後である。
   登録と検索には平衡木を使う。重複の位置は描画後の段落番号と命令番号であり、原稿のバイト位置は未接続である。
3. 折り返しの前に参照を通常の本文に変換する。改ページ後に、行に含まれる参照範囲と
   参照先の段落の先頭から PDF 内リンクを作る。行末の番号は本文の基本書体と字号で組む。
   印刷用の入口は `math_pdf --flow` である。ページ番号の扱いは後述する。

[HTML 出力の試作](../../crates/yu-core/examples/math_pdf/html.rs)は同じ Yulang の
`article` と番号付けの handler を一度実行し、PDF と共通の索引で前方参照、重複、
参照先の種類を検査する。本文はエスケープし、数式は対応する属性なしの MathML 要素を
検査した後、ブラウザで描く。位置合わせの二列は共通のグリッドに置く。フォントの
指定は明朝系とゴシック系の近似であり、PDF と同じ字形や改行を保証しない。
`data-source` には最も内側の原稿範囲だけを残す。

```sh
cargo build -p yu-core --features syntax,pdf --example math_pdf
M=target/debug/examples/math_pdf
A=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
J=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
K=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >target/paper.yu
cat notes/verification/yumark-references.yum >>target/paper.yu
"$M" --flow target/paper.yu target/paper.pdf '𝑥𝑦𝑎𝑏𝑐+−=0123456789√()' "$A" "$J" --body "$K"
python3 -B tools/census/yumark_references.py "$M" "$A" "$J" "$K"
"$M" --html target/paper.yu target/paper.html
"$M" --map --flow target/paper.yu target/paper.pdf '𝑥𝑦𝑎𝑏𝑐+−=0123456789√()' "$A" "$J" --body "$K" >target/paper.json
# プレビューと検査には pypdf と mutool を使う。
python3 -B tools/census/yumark_preview.py target/paper.json target/paper.pdf target/preview.html
python3 -B tools/census/yumark_links.py "$M" "$A" "$J" "$K"
```

§6 では末尾の文書引数を通常のブロック引用と同じラムダへ写し、名前付き引数と合わせて
一つの適用に渡す。原稿から段落列への描画と、その列に対する `numbering` の捕捉は別の計算になる。
和欧間空白は `BoxPlacement.boundary_width` の境界幅に和文側の 1/4 字を与える。
[BoxPlacement.numbered_inset](../../lean/Yulang/BoxPlacement.lean) は自然数の幅と
二倍座標で、収まるときに中央を越えず間隔を満たす最大の横位置を証明する。
字形分類、浮動小数点での描画、登録表、ソースから核への対応の証明は含まない。

## 章節の番号と文献へのリンク（2026-12-17）

[奇数の和の原稿](../verification/yumark-bibliography.yum)を、同じ
[テンプレート](../verification/yumark-math-script.yu)から HTML と PDF に組む。
[文書テンプレートの規則](../../spec/yumark.md#章節の採番と文献引用確定文書テンプレート)に沿い、
採番と書誌の書式を Yulang で指定する。

- `chapter` と `subsection` が章と節を開始する。`section` は従来どおり著者が
  タイトルを与える見出しで、番号を進めない。章節を使わなければ従来の通し番号になる。
  番号を付ける見出しでは段落途中と直後の改ページを禁止する。
- `numbered` は章の開始で節を、章または節の開始で定理、式、図、表の各カウンタを
  初期化する。第2章直下では「定理2.1」、第2章第3節では「定理2.3.1」「(2.3.1)」
  から始まる。`figure` と `tabular` で図表を自動採番する。`caption` は手動のまま使える。
  目次や参照は番号を消費しない。
- `work` で登録した順序と、本文に現れる順序を区別する。本文が B, A, B なら
  引用は [1], [2], [1] で、一覧には B, A だけが残る。文献の名前と図表などのラベルは
  別々に検索する。未登録の引用はその位置、二重登録は一覧の位置と各項目の順番を示す。

著者は次のように番号の囲み方と書誌の出し方を関数で渡せる。既定の
`bibliography books` は `bibliography_with work_mark work_text books` に相当する。

```text
\my b = work "x" "青山" "例題集" "年報" 2025;
\my mark (x:int) = "〈" + x.show + "〉";
\my short (p:publication) = p.title + " " + p.year.show;
\my sources () = bibliography_with mark short [b];

例題集\bib("x")を参照。

\sources()
```

一原稿に一つの一覧を置く試作である。一覧は引用より前にも置ける。書誌は一件一段落の
文字列であり、外部のデータベースは読み込まない。番号と書誌の関数は登録順に全件について
一度ずつ評価するので、未引用の文献にも実行される。キーと番号の文字列にタブと改行は使えない。

### 解決の順序と検査

[文献の解決](../../crates/yu-core/examples/math_pdf/bibliography.rs)は、完成した
描画命令列から引用の初出順と登録表を作る。番号は一覧の位置に、書誌はキーに対応する。
初出順で書誌を各位置に割り当て、使わなかった位置を除いてから段落番号とリンク先を決める。
書体や原稿位置の命令は動かさない。一覧での原稿位置は一覧を描いた埋め込みを指す。
登録と初出判定には平衡木を使い、参照のために埋め込みを再実行しない。

§6 の核では書誌は通常の構造体、章節と環境の採番は shallow handler と再開である。
[Lean の定理](../../lean/Yulang/CitationOrder.lean)は任意のキー列について、初出の位置、
重複の除去、後続の引用による位置の不変性と参照先の一致を示す。カウンタについては
最後のリセット以降の同種の事象数で次の番号が決まる。Rust のテストは3種類のキーで
長さ6以下の全1,093列をリストの計算と照合する。Yulang の handler からのイベント生成、
Rust の実装との同値性、PDF の座標、§6 全体の健全性はこの証明の対象外である。

```sh
cargo build -p yu-core --features syntax,pdf --example math_pdf
M=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
A=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
J=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
K=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
mkdir -p target
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >target/paper.yu
cat notes/verification/yumark-bibliography.yum >>target/paper.yu
"$M" --html target/paper.yu target/paper.html
"$M" --map --flow target/paper.yu target/paper.pdf '𝑥𝑦𝑎𝑏𝑐𝑛+−=0123456789√()' "$A" "$J" --body "$K" >target/paper.json
python3 -B tools/census/yumark_preview.py target/paper.json target/paper.pdf target/preview.html
python3 -B tools/census/yumark_bibliography.py "$M" "$A" "$J" "$K"
```

## 見開きの設定

[印刷用テンプレート](../verification/yumark-math-script.yu)の `page_setup` は用紙の寸法と
余白、行送りを pt で受け取る。[見開きの例](../verification/yumark-spread-settings.yum)を
[奇数の和の原稿](../verification/yumark-bibliography.yum)の前に置くと、左の 2 頁の柱は
「図形から考える」、右の 3 頁は「隣り合う平方数の差」となる。

```text
\my stock = page_format {width:419.53,height:595.28,inner:62,outer:34,top:68,bottom:68,leading:19};
\my setup () = page_setup {left: "chapter",right: "section",first:2,position: "outside",prefix: "― ",suffix: " ―"} stock;

\setup()
```

| 引数 | 設定 | 省略時 |
|---|---|---|
| `left`, `right` | `"chapter"`, `"section"`, `fixed_head "固定文"`, `"none"` | ともに `"none"` |
| `first` | 開始番号 | 1 |
| `position` | `"inside"`, `"outside"`, `"left"`, `"right"`, `"center"`, `"none"` | `"outside"` |
| `prefix`, `suffix` | ノンブルの前後の文字 | 空文字列 |
| `hide_head`, `hide_number` | 先頭の柱、ノンブルを個別に隠す | ともに `false` |

文書全体で設定は一組とする。`page_setup` 自体がない原稿では従来の A5、左右 48 pt、
上下 68 pt、行送り 19 pt、柱なし、右下のノンブルを保つ。HTML には印刷設定を出力しない。
`chapter` が章、`subsection` と `section` が節の印を付ける。柱には自動番号を除いた題を使う。
印刷時には基本書体で一行に収まることと、描く側の余白が行送りの 2 倍以上あることを検査する。
文字列にはタブと改行を含められない。

[仕様](../../spec/yumark.md#見開きと柱とノンブル確定文書テンプレート)に沿い、
[組版器](../../crates/yu-core/src/typeset/pdf/mixed/book.rs)は内外の幅の和を用いて一度だけ
改行を選ぶ。脚注を置き終えた後に段落の先頭位置を求め、柱の更新とリンク先の両方に使う。
印刷番号は開始番号と物理ページの添字の和とし、リンクと原稿位置の表には物理ページを使う。
柱とノンブルを本文の原稿範囲には含めない。

§6 では通常の構造体、名前付き引数、描画辞書により有限な設定を作る。
[PageSlots](../../lean/Yulang/PageSlots.lean) の `layout_iff` は任意の開始番号について成り立つ。
`spread` は連続ページでの余白の交換と合計の不変性、`heads_append` は見出し列を分割しても
先頭に選ぶ値と最後に引き継ぐ値が保たれることを示す。章と節の組合せ、脚注を含む段落位置の抽出、Rust との
同値性や実際の描画はこの証明に含めない。

上の文献の例と同じフォント設定で実行する。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >target/spread.yu
cat notes/verification/yumark-spread-settings.yum >>target/spread.yu
echo >>target/spread.yu
cat notes/verification/yumark-bibliography.yum >>target/spread.yu
"$M" --map --flow target/spread.yu target/spread.pdf '𝑥𝑦𝑎𝑏𝑐𝑛+−=0123456789√()' "$A" "$J" --body "$K" >target/spread.json
python3 -B tools/census/yumark_spread.py "$M" "$A" "$J" "$K"
```

## ページ参照

本文に「定理 1 は［参照先のページ］頁」と書く。予約幅を改行計算に含めておき、参照先が
9 頁から 10 頁に移っても、数字を入れる処理で行の幅や分割位置を変更しない。
原稿の編集で位置が変わることは許す。同じ配置結果への数字の補完が本文を動かさないことを検査する。

### 平方と面積〔2026-12-17、見本の実装〕

[仕様](../../spec/yumark.md#ページ参照と目次確定文書テンプレート)に沿い、
[テンプレート](../verification/yumark-math-script.yu)の `section` が見出しに印を付ける。
文書を評価した後、`article` は見出しの位置を集め、`outline` の位置で順番に参照を出す。
章を増減しても目次のために文書の effect を再実行しない。見本の `h` は `together` で
見出しの途中と直後の改ページを禁じる。`caption` は図表の直後と表題内に同じ制約を与える。
名前と見出しの文言、図表番号、注記号はこの見本では著者が渡す。

`page_slot "88" name` は「88」の字幅を予約する。数字の幅が異なる書体では 2 桁でも
収まるとは限らない。本文の数字は箱の右に寄せる。目次では末尾の箱自体も右端に置く。
位置表を出さない `--flow` でも診断用に描画中の原稿範囲を残す。ページ番号と見本の幅は
同じフォント単位で比較し、診断時に pt に換算する。HTML の `named` は同じ索引から
見出しを引く。見本の `fig` は PDF にだけ参照の後の括弧と「頁」を付ける。

[改ページ](../../crates/yu-core/src/typeset/pdf/mixed/cuts.rs)では、各脚注をあらかじめ
折り返し、空きと合わせた高さを参照記号の行に加算する。候補区間の脚注高は累積和の差、
本文高は最初と最後の基線と上下寸法から求める。候補ごとの計算は定数時間である。
禁止位置で切る候補を除き、ページ数、余白の二乗和、先のページの行数の順序を保つ。
決定後に各ページの脚注を下端から総高さだけ戻した位置から本文順に置く。
脚注の記号と本文は原稿の同じ呼び出しを指す。HTML の脚注は末尾に集め、往復リンクを付ける。

`sketch` は幅、高さ、線幅と線分の端点を 1/1000 字単位で取る。`grid` は長方形の文字列配列を
受け取り、PDF では各セルを測り、列ごとの最大幅から列の開始位置を決める。線画と表はそれぞれ
一つの箱であり、原稿への逆引きも箱単位である。現在の受け渡しではセルと脚注は単一行の文字列、
セル内のタブは扱わない。脚注の文字列は版面幅に合わせて折り返す。

§6 の核ではこれらの組み立ては関数、レコード、列、描画辞書、既存の effect の適用である。
配置の確定と補完は得られた命令列に対する後処理である。
[PageSlots](../../lean/Yulang/PageSlots.lean) の `layout_iff` は、任意の予約列と印字列について、
補完がその印字列で成功することと、全位置・寸法が元の予約列と一致し、各番号が宛先に対応して幅に
収まることの同値を示す。`attached_height` は脚注高の累積和による計算、`disjoint_iff` は
容量の検査と上下の領域が重ならない条件の同値を示す。実際の字形計測、アンカーの抽出、
制約を加えた改ページ探索全体の最適性、Rust との対応は未証明である。

先の `M`、`A`、`J`、`K` を使って次のように検査できる。
[回帰検査](../../tools/census/yumark_pages.py)では参照先を 9 頁から 10 頁に変え、
参照を含む行の全矩形が不変であること、章の挿入で目次と宛先がともに変わることを調べる。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >target/book.yu
cat notes/verification/yumark-chapters.yum >>target/book.yu
"$M" --map --flow target/book.yu target/book.pdf '𝑥𝑦𝑎𝑏𝑐+−=0123456789√()' "$A" "$J" --body "$K" >target/book.json
"$M" --html target/book.yu target/book.html
python3 -B tools/census/yumark_preview.py target/book.json target/book.pdf target/preview.html
python3 -B tools/census/yumark_pages.py "$M" "$A" "$J" "$K"
```

## 等幅での行分割と改ページへの接続

[等幅の仕様](../../spec/yumark.md#等幅での行分割確定最初の核に限定)を適用する。
Y3 側の `layout().paragraphs` は `list str` である。各文字列を一度取り出した後の
[Rust の入口](../../crates/yu-core/src/typeset.rs)は文字列の列、行幅、ページ容量、
分割できない区間の総数の予算だけを受け取る。各行は段落内の UTF-8 バイト範囲、
表示する部分の終端、使用列数を持つ。原稿中の引用や埋め込みの位置への逆変換は含まない。

### 測定

`unicode-linebreak` の候補と `unicode-segmentation` の拡張書記素境界を先頭から
突き合わせる。隣接する二つの候補の間を一区間とする。空文字列には幅 0 の一区間を置く。
区間の末尾から強制改行の区切りと半角空白を外し、残りを `unicode-width` の通常の幅で
測る。区切り、末尾の空白、本体を区別し、空白の列数を別に記録する。
これは固定列の検算用の測定であり、フォントの字形の選択や日本語の禁則全体は扱わない。

### 改行の選択

[Lean の核](../../lean/Yulang/LineBreaking.lean)では区間を `Piece` とし、位置は
残りの区間数で表す。残り `n` から `m < n` へ移る一行の幅は、各区間の本体と空白の幅の
総和から最後の区間の空白を引いた値である。最後の区間より前に強制改行があれば
その行は使えない。残りが 0 になる行だけ余白の費用を 0 とする。

`Paragraph.table` は残りの少ない順に、行数、費用、各行の後の残り区間数の列を
辞書順で最小化する。同じ一行を前に置いても優劣が変わらないので、各位置に最適解が
一つあればよい。`Paragraph.optimal` は計算結果と最適な分割の必要十分条件を与える。
`layout_iff` はすべての段落についてその分割を選び、得た行数に対して最適な改ページを
選ぶことと、両方の計算結果を返すことの同値性を示す。`impossible` は段落ごとの
最適な分割に合法な改ページを組み合わせられない場合に限り解なしとなることを示す。

Rust は開始位置を末尾から一つずつ戻し、収まる最も遠い終端も左へ動かす。
各区間が単独で収まれば、すべての接尾部を少なくとも一通りに分割できる。
接尾部から先頭の区間を取り除くとき、最初の行を短くするか空になった行を取り除けるため、
最少行数は増えない。そこで同じ開始位置から終端を手前へ動かす際に、残りの最少行数が
増えたら比較を打ち切れる。候補ごとの幅は累積値の差で求める。

一区間あたり一度の表の更新と、比較した候補数分の処理が必要になる。区間数を N、
最も多くの区間を置ける一行の区間数を K とすると、測定後の行分割は時間 O(NK)、
領域 O(N)。幅が正の区間だけなら K は行幅以下になる。幅 0 の区間を含む場合や行幅を
大きくする場合に同じ上界は使えない。改ページの費用は別に数える。

## 実フォントの字形と PDF

[印刷用の仕様](../../spec/yumark.md#実フォントによる最初の-pdf確定横書き一段に限定)を
[横書き一段の見本](../../examples/yumark_paper.yu)で検査する。用紙寸法とリンク範囲を
[別のデータ](../../examples/yumark_paper.json)で渡す。見本の二つの数値は Yulang 側で計算し、
`JoinInline` で前後の文字列と合わせる。`layout` が返す `flow_box` と
`RenderBlock` の扱いは[段落列](#段落列からの辞書要求と実行)と同じである。
描画後の文字列から先では辞書の選択も埋め込みの実行も行わない。

- [字形の生成](../../crates/yu-core/src/typeset/pdf/shape.rs)は Rustybuzz を使う。
  Unicode の改行候補で区切った区間の本体と末尾の半角空白を別々に測り、指定フォントの
  整数の送り幅と、字形クラスタが占める UTF-8 バイト範囲を保持する。同じ文字列の
  字形列は一回の組版内で共有し、段落上の位置は出現ごとに加算する。
- [行とページの計算](../../crates/yu-core/src/typeset.rs)は等幅と共通である。
  紙面の幅から左右の余白を引き、フォント単位に換算して切り下げた値を行幅とする。
  紙面の高さから上下の余白を引いて行送りで割り、切り下げた値をページ容量とする。
- [描画](../../crates/yu-core/src/typeset/pdf/draw.rs)では行ごとに確定済みの字形列を
  Krilla に渡し、フォントの使用部分を埋め込む。柱とページ番号は余白に描く。
  リンクは字形クラスタの境界を確認してから、各行の表示範囲との共通部分を取る。
  先頭の字形までの送り幅と末尾までの送り幅を使い、正の幅を持つ部分に下線と
  PDF の URI 注釈を付ける。高さはフォントのアセンダからディセンダまでとする。
  字形の範囲の検索には段落内で整列した位置を使い、リンク一つにつき最初の対象行を
  二分探索して重なる行だけをたどる。

[GlyphLayout](../../lean/Yulang/GlyphLayout.lean) は整数の送り幅を入力とする。
`measured` は行末の空白を出力しない場合の送り幅の総和が `LineBreaking` の幅に
一致すること、`chosen_fits` は行分割の解の各行でその総和が指定幅以下になることを示す。
`hit_iff` は行に切り詰めた半開区間への所属と、元のリンクと行の両区間への所属が同値で
あることを示す。字形の輪郭の収まり、バイト位置から字形への変換、実数座標の丸め、
生成した PDF の正しさは定理に含まれない。

## 改行と改ページを同時に選ぶ場合

[評価順](../../spec/yumark.md#改行と改ページの同時最適化確定固定行高の選択肢)を
[JointLayout](../../lean/Yulang/JointLayout.lean) と [Rust の探索](../../crates/yu-core/src/typeset/joint.rs)
で共有する。入力は描画済みの段落列であり、辞書の解決や原稿中の計算を探索ごとに繰り返さない。

状態には残る区間数と現在のページに配置済みの行数を持つ。次の一行を選び、直後で改ページするか
同じページに続けるかを試す。最後の行では必ずページを閉じる。段落の途中の断片も 2 行以上
という条件は、各行について同じページかつ同じ段落に前後どちらかの隣があるか、または
その一行で段落全体を占めるかで判定できる。前の隣がある条件は段落の先頭でなく配置済みの
行数が正であること、次の隣がある条件は段落末でも改ページでもないことである。

各遷移で残りの区間数が減る。先頭に同じ選択を足しても評価順が保たれるので、
各状態に最良の続きを一つ保存する。Lean の `Paper.correct` と `Paper.impossible` は
遷移列に対する最適性と解なしを扱い、`Pagination.neighbour_iff` は一つのページと段落の
交わりについて隣の条件と従来の断片条件が同値となることを示す。段落ごとに少なくとも
一区間（空の段落にも一つ）を渡す。Rust の全入力での対応は未証明である。

Rust は最短行数の合計を容量で割って切り上げた下限に二段階の解が届けば、その解を返す。
同じ総行数で各段落を最短に保つと、縦の費用は段落ごとの行数だけで決まり、横の費用と
改行位置は独立に最適化できる。すでに各区間が別々の行を占め、別の改行がない場合も探索を省く。
ほかの場合は、後続の改行位置列の順位を次の改行位置と組にして各状態の順位を付け直す。
改行位置列が等しいときだけ同じページの継続を優先する。行末候補の最大数を K、区間数を N、
容量を H として追加探索は O(N H (K + log H)) 時間、復元用に O(N H) 個の 32 ビット値、
直近の行の費用と順位に O(K H) 個の状態を使う。追加探索の N H が 800 万を超えた場合は
資源制限 `StateLimit` を返し、配置不能の `NoPagination` と区別する。

### 和文の送り幅

[字間の計算](../../crates/yu-core/src/typeset/pdf/spacing.rs)は、字形クラスタの境界を調べる。
最初の実装は Unicode Script の Han、Hiragana、Katakana と明示した約物などを対象とする。
開閉括弧と句読点の半角詰めは左右とも送りが 1 em のときに行う。区間内の詰めはその幅に含める。
区間をまたぐ詰めは右の区間の開始位置とそれ以降の累積位置から引き、改行で左右が離れた場合には
差し引かない。半角と 1/8 字はフォントの整数単位で切り下げる。

字間の配分は調整できる箇所の数で予算を割り、余りの個数だけ先頭から 1 単位を足す。
`JointLayout.distribute` は合計と上限を示す。PDF の送り幅とリンク用の累積位置を
同じ値で更新してから注釈を配置する。和文の詳細な禁則表、プロポーショナル約物の詰め、
字形の輪郭どうしの衝突検査は扱っていない。

## 重み付きの組版と段落間隔

[方針を指定する原稿](../../examples/yumark_window.yu)では `title` と `str` を別々の
`RenderBlock` で描く。どちらも共通の `flow_box` に収め、見出しであることを `part.head` に残す。
`policy` は通常の Yulang の構造体である。§6 の型推論に新しい形式は加えず、従来の
role・構造体・段落列の扱いを使う。実行後の有限データから先は組版器が扱う。
[組版の核](../../lean/Yulang/WeightedLayout.lean)の入力は測定済みの区間と見出しの印と方針である。

[組版例の入力](../../crates/yu-core/examples/typeset.rs)は従来の段落長で始まる形式に加え、
先頭行 `Yumark/1` を認識する。続く 9 行は順に `target`（百分率の整数 0〜100）、
`line`、`tail`、`tracking`、`page`、`gap`（重み）、`low`、`normal`、`high`（間隔）である。
重みと間隔は 0〜65535 の整数で、間隔は非減少でなければならない。以後は段落ごとに
`H` または `P` の行、UTF-8 バイト数の行、指定バイト数の本文と区切りの改行が続く。
この入力は重み付きの同時最適化を選ぶ。判定に本文の内容を使わない。

### 縦の局所最適化

配置済み行数に加え、同じページで段落をまたいだ回数を持つ。ページを閉じるとき、
高さを行送りの千分の一単位に切り下げ、各行 1000 を引いた残りを R、間の個数を n とする。
標準間隔を d、合計を T とすると、T は n 倍した上下限を満たし、かつ R 以下となる。
各間の幅を gᵢ として、正規化前に次を最小にする。

```text
page × (R − T)² + gap × Σ (gᵢ − d)²
```

幅の差が 2 以上ある対で長い側から短い側へ 1 移すと、偏差の二乗和が減る。
したがって T を n で割った商とその次の整数にそろえればよい。間がなければ T は 0。
T を 1 増やす際には最短の間が 1 増え、その二乗費用の増分は非減少である。
下の空きの二乗費用も同様なので、[Rust](../../crates/yu-core/src/typeset/policy.rs) は
隣接値の比較で最小点の左端を二分探索する。Lean の `Gap.best` は均等配分の各合計を
比較する参照実装を扱う。二分探索自体と配分の交換論法は形式化していない。

### 全体の探索

各行の横の三項と、ページを閉じる場合の縦の二項をそれぞれ正規化し、各々 10 億倍して
小数部分を切り捨てた整数を加える。段落末の不足は百分率との積で計算し、比較前に
整数の文字数へ丸めない。和文の伸ばせる字間の数は改行候補ごとの累積値の差で求める。
`Sheet.correct` は遷移列に関する最適性、`Sheet.impossible` は解なしを示す。
見出しの行からはページを閉じる遷移を作らない。従来の最少ページ数による探索の省略は、
同じ行数でも費用が変わるため、この方式には使わない。

段落境界の個数の状態数を G とすると、復元表は N H G 要素で、従来と同じ 800 万要素の
資源制限を適用する。ページ内の最初と最後の段落は最低 1 行ずつ必要である。
間に挟める段落数の上限を、各段落の最短行数と長さ H − 2 の行数予算から一度の走査で求める。
間隔の最大が 0 の場合は G = 1 にできる。縦の費用は行数と間の個数の組ごとに一度だけ求める。
既存 API が返す `squared_slack` は従来の行末と空き行数の検算用である。

## 改ページの検算

2026-12-17 に決定した[固定行の規則](../../spec/yumark.md#固定行の改ページ確定最初の核に限定)を検算する。フォントの差を除くため、各行の高さを 1、ページの容量を 6、
段落の行数を順に 3、4、6 とする。段落間の空きは 0。分割する段落は各ページに少なくとも
2 行ずつ残す。段落の終わりで区切る場合はこの制約を受けない。この固定行の核では、
ページ数を最小にし、同じページ数なら最終ページを含む全ページの余白の二乗和を最小にする。

13 行を 2 ページに置くことはできない。3 ページに収まる配置は次の 6 通りである。

| 各ページの行数 | 余白の二乗和 |
|---|---:|
| 5・4・4 | 9 |
| 5・5・3 | 11 |
| 3・4・6 | 13 |
| 3・6・4 | 13 |
| 5・2・6 | 17 |
| 5・6・2 | 17 |

前から許される限り詰めると 5・6・2 になる。選んだ評価式では 5・4・4 が最適である。
ただし最終ページの余白を数えないと、5・6・2 の費用は 1、5・4・4 は 5 に変わる。
論文の最後のページと、二段組の左右の段で同じ評価を採るかはここから決まらない。

最初の核は、先頭から配置済みの行数を頂点とし、次の一ページに収まる合法な区間を辺とする
有向非巡回グラフである。辺にページ数 1 と余白費用を付け、組の辞書順で最短路を求める。
同じ段落を三つ以上に分ける場合は中間の断片も検査する。
行が固定され、費用が辺ごとに加算できる場合の探索は、候補辺の列挙後に頂点数と辺数の和に比例する。
候補生成や脚注、異なる行幅を含む一般の場合の時間をこの評価から推定しない。

対照例として容量 2 に 3 行の段落一つを置くと、2 行ずつ残して分割する解はない。
この場合には解なしを返す。また容量 4 で 5 行の段落一つなら、
余白費用 5 で並ぶ 3・2 と 2・3 のうち、先のページに多く入る 3・2 を選ぶ。

### 固定行の計算と証明

[Lean の核](../../lean/Yulang/Pagination.lean)では、段落とページは行の半開区間である。
`Document.Legal` は行を先頭から連続して消費し、全段落と各ページの共通部分に
分割制約を課す。位置 `i` が段落の内部なら、そこから始まるページには同じ段落の
次の 2 行が必要である。終端 `j` については直前の 2 行を調べる。
ページの途中に丸ごと収まる段落に検査は不要である。この両端の判定と全段落の検査の
同値性が `edges_iff` である。

末尾から順に、位置ごとに残りの最適解を一つ記録する。末尾の答えは空の配置で、
到達不能な位置とは区別する。正の行数だけを次の一ページとして試すので、
必ず計算済みの位置に進む。同じ長さのページを先頭に足しても解の優劣は変わらない
（`prefix_mono`）。`table_correct` は全位置で表の答えが合法かつ最適であり、
解が存在すれば表にも解があることを帰納法で示す。`optimal`、`unique`、
`impossible` は原稿全体での最適性、一意性、解なしの必要十分条件である。

[Rust](../../crates/yu-core/src/pagination.rs) は各位置に、段落内部かを表すフラグ、
解があればページ数、費用、最初のページの行数を持つ。先頭の行数を決めれば残りの
開始位置が一意なので、比較にはこの三つで足りる（`compare_pages`）。
総行数 `N`、ページ容量 `C` なら、表の構築は時間 `O(N min(C,N))`、領域 `O(N)`。
容量を固定すれば総行数に対して線形となる。最後に先頭から選んだ長さをたどる。
この計算量は Rust 版のものである。Lean 版では全段落のリストから内部判定を計算し、
表にもリストを使う。

[照合器](../../tools/census/Pagination.lean)が Rust と Lean の解を比較し、
[Rust の独立な検算](../../crates/yu-core/tests/pagination.rs)では小さい入力の
全分割を試す。Rust の全入力に対する対応は未証明である。型検査と描画は
[統合設計 §6](2026-12-15-unified-inference.md) の範囲であり、この核の入力には
型変数、辞書、再開可能な計算は一つもない。[等幅での行分割](#等幅での行分割と改ページへの接続)から段落ごとの行数を受け取る。

## 証明と照合の境界

1. Y3 の文書値から描画までについて、[§6](2026-12-15-unified-inference.md) の
   `Instance` と `SafePrefix` で任意の具体化、辞書と描画時の effect を扱う。
2. 印刷用データへの変換が、描画順と参照先を保ち、組版側へ未評価の式を残さないことを調べる。
   実際の出力データと検査器の対応も必要になる。
3. 固定行の核では停止する Lean の関数を定義し、合法性、最適性、一意性と解なしの判定を証明した。
   伸縮や強制改ページ、脚注や図表を加えた場合の証明は残る。
4. ページ参照の補完前後で、行とページの分割および予約した箱の位置と寸法が同じであることを確かめる。
   字形の生成と PDF の正しさは別の検査対象として残る。

## 参考にする設計

- [TeX by Topic 第19章](https://tug.ctan.org/info/texbytopic/TeXbyTopic.pdf#page=178) から、
  改行候補の表現と行の評価方法を分けて検討する。
- [SATySFi の箱](https://github.com/gfngfn/SATySFi/blob/master/src/backend/horzBox.ml)と
  [ページ分割](https://github.com/gfngfn/SATySFi/blob/master/src/backend/pageBreak.ml)から、
  横と縦の構造、分割される枠、脚注、位置が分かった後の処理を調べる。
- [日本語組版処理の要件](https://www.w3.org/TR/jlreq/) を和欧混植や禁則の例の出発点とする。
  [CSS Fragmentation の orphans と widows](https://www.w3.org/TR/css-break-3/#widows-orphans)
  はページをまたぐ段落の用語と検査例の参考にする。いずれも全規則への準拠を宣言するものではない。

## タプルによる結合と差分更新の検討〔提案、2026-12-16〕

持ち主の提案に基づく比較である。現行の [引用式の例](../verification/2026-12-16-type-sharing/quotation.yu)
は二分木と `JoinInline` を使う。

### 通常の辞書に戻す場合

三葉 `A B C` のそれぞれを作成直後に描き、結果を並べて
`RenderInline(F, (I, I, I))` を要求する。`I` は形式 `F` の `inline` である。
値の型が異なる場合でも親が受け取る型は一つに決まる。異種タプル
`(A, B, C)` 自体を描く実装は、著者がタプルを一つの要素として埋め込む場合にも役立つ。
未描画の三葉を一括評価すると、最初の描画が次の要素の評価より後になる。
また、描画済みの組と同じ型の値を直接埋め込むと、同じ辞書が使われる。

`impl RenderInline html (str,str,str)` は現状の Y3 で
`Unsupported(TypeExpression)` となった。実装には辞書の入力キー、照合、開いた要求、
本体引数の検査、具体化時の選択を通した積型の対応が必要になる。
最初の候補は要素型を一度だけ持つ同型反復のキーである。要素がすべて同じと
確定するまで異種のキーと区別する。通常の組と専用の列型のどちらにするか、
対応する長さと括り方、利用者が書く実装の数は未決。多段落に使う `blocks 'b` も
描画済みの子を渡す。こちらでは `RenderBlock` を使う。

### 木の形と編集

[試算](../verification/2026-12-16-type-sharing/edits.py) と
[全結果](../verification/2026-12-16-type-sharing/edits.csv) は各葉に別々の安定した
識別子があると仮定する。長さを最大分岐数で等分し、余りは右に配る。
新しい木で、子の並びと内容が同一の部分木として再利用できない枝を数えた。
入力は 10 万葉。処理系の実測時間、メモリ使用量、実際の再実行回数は測っていない。

| 最大分岐数 | 中央を置換 | 先頭に挿入 | 中央に挿入 | 末尾に追加 |
|---|---:|---:|---:|---:|
| 2 | 16 | 97,902 | 47,903 | 2,115 |
| 4 | 8 | 53,984 | 25,830 | 2,335 |
| 8 | 6 | 34,936 | 16,212 | 2,519 |
| 16 | 4 | 37,246 | 17,830 | 1,593 |
| 32 | 4 | 33,131 | 16,219 | 698 |

先頭への挿入で二分木は 100,000 枝中 97,902 枝、最大 32 分木は 33,825 枝中 33,131 枝が変わる。
分割位置で多数の子が入れ替わる。置換の深さだけで分岐数を決めることはできない。
文書の保存には編集位置の周辺だけを作り直す木を使える。一方、枝を描く呼び出しは
値にも副作用にも現れる。保存した木の編集履歴で描画順を決めると、同じ原稿の
一括処理と結果が食い違う。まず段落の境界で行内の再計算を切り分ける。

### 一括処理との照合順

1. 差分コンパイル。構文の内容と出現位置を分ける。名前解決環境、演算子、可視な
   impl 候補集合、依存するスキームをキーに含める。候補の追加による曖昧さも無効化する。
   SCC 内の弱い変数は単位全体で共有し、一般化済みのスキームは使用ごとに具体化する。
   公開型と依存が同じなら、実装変更を呼び出し元の再型検査まで伝播させずに済む場合がある。
   実行結果の依存には本体の変更を伝える。診断は新しい位置に対応付ける。
2. 差分実行。まず閉じた入力と追跡可能な依存だけで成功した不変の結果に限定する。
   行が空でも発散、回復不能な停止、参照の同一性、外部入力を考慮する。
   `say`、時計、可変参照、継続の再開は呼び出しを消さない。辞書選択結果を共有しても
   本体は描画ごとに実行する。出力、操作の順序と回数、停止位置を比較する。
3. 差分組版。段落の描画結果、フォント、幅、スタイル、言語を使って行分割を再利用する。
   改ページは未処理の脚注、配置待ちの図、番号、累積コストなど後続に効く状態を含める。
   全体最適化なら境界の全候補とコストの一致が必要で、直前の一頁の見た目だけで打ち切れない。
   予約幅を保つページ参照の数字は最後に再描画する。頁の配置、参照先、孤立行を比較する。

最初の検査では同一内容への再編集、先頭挿入、辞書追加、同じ型の本体変更、
9 頁から 10 頁への移動を対象にする。キャッシュを無効にした一括処理を比較対象とする。

### 本文の差し替えと段落の再利用〔試作、2026-12-18〕

`math_pdf` の `--session` は一つの原稿を繰り返し組むための入口である。
端末またはエディタから次のように起動し、保存のたびに標準入力へ `build` と改行を送る。
EOF で終了する。自動監視は行わない。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
"$bin" --session --map --flow paper.yu paper.pdf '𝑥𝑦+−=0123456789√()' \
  "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)"
```

成功時は標準出力の JSON 一行で `ok`、コードを再利用したかを示す `reused`、
再利用した段落数 `reused_paragraphs`、原稿と紙面の対応 `map` を返す。
`--map` を省くと `map` は `null`。診断時は `ok` が偽で `error` に内容が入る。
コンパイル、実行、組版が成功してから PDF を書く。実行が起こした入出力の巻き戻しや、
出力先への書き込み自体が失敗した場合の原子性は保証しない。
`--session` の直後に `--timings` を置くと、工程別の時間も標準エラー出力に記録する。

- [処理系の ManuscriptSession](../../crates/yu-core/src/effect/nominal/syntax/script/document.rs)
  は毎回原稿を読み直す。標準 prelude、ファイル、位置を受け取る描画形式と field は
  セッションごとに固定する。末尾に原稿があり、演算子の局所宣言がなく、ヘッダーと
  `...` の直前までのバイト列が一致する場合、末尾だけを同じ構文解析器に渡す。
  それが一個の `Manuscript` としてエラーなしに読めたら、保持していた構文木の
  最後の子を置き換え、全体の位置と意味解析用の木を作り直す。それ以外は全文を解析する。
  これと独立に、実行できるコードを再利用するかどうかを決める。`...` より前のソース、組み込み機能の選択、
  描画呼び出し、葉の種類と順、局所定義と埋め込み式の構文を照合する。可変部分は
  原稿上の範囲、本文文字列、埋め込みのない単独の数式から生成した MathML に限る。
  同じ形なら順序どおりにこれらを非公開の文字列入力へ入れ直す。差し替える全スロットの
  所有権と命令列を先に検査する。モジュールのリンクが必要な場合や、構文の変化で
  依存が変わり得る場合はコンパイルからやり直す。コンパイル失敗時に以前のイメージは更新しない。
- §6 の型付けと実行順を維持する。利用者が定義した関数の戻り値、要求、継続は使い回さない。
  たとえば同じ原稿を二度描くプログラムの埋め込みは、更新のたびに二度実行する。
- コードを再利用できる文書では [VM の表](../../crates/yu-core/src/recursive/branch/vm/primitive/memo.rs)
  をそのイメージに持たせる。書記素数、十進整数の読取り、行数、改行数と最終行の書記素数、文字列の分割と
  最初の区切りでの分解を対象とする。毎回、命令の種類とその時点の全引数を照合し、
  一致した場合に限って計算済みの全出力を使う。出力先を上書きする前の継続用の退避は毎回行う。
  2026-12-18 の変更で、分割は入力と区切りの合計 4096 バイト以内、結果 513 個以内で保持する。
  区切りがバイト列としても現れない場合は書記素の境界に一致する可能性がない。
  この場合の分割は元の不変な文字列一個、最初の区切りでの分解は不一致とする。
  バイト列があれば従来どおり書記素の境界を検査する。
  失敗した実行中の項目も純粋な命令が完了していれば有効である。再コンパイルで表を破棄する。
  [PrimitiveMemo.replay](../../lean/Yulang/PrimitiveMemo.lean) は計算をキーの関数として
  与えた場合の状態遷移の一致と、更新後も表の全項目が正しいことを示す。
  Rust でのキーの選び方、文字列処理そのもの、VM の命令列との対応は照合試験の範囲である。
- 同じ文書イメージで、[短いリストの構築](../../crates/yu-core/src/recursive/branch/vm/lists/memo.rs)
  にも表を持つ。単要素では値の種類と内容を、連結では左右の不変な根の同一性を順序込みで照合する。
  表に残す連結節自身が両方の根を所有し、照合中にアドレスが再利用されることはない。
  型変換、書込み、継続のための退避は今回の命令に従う。対象と保持量の上限は
  [測定記録](../verification/yumark-stages.md)を参照。
- [通常のスクリプト VM](../../crates/yu-core/src/recursive/branch/vm/select.rs) は命令の検査後に、
  同じ真偽値で選ぶ連続した非公開フィールドをまとめる。条件は最初の書込み先より前にあり、
  この列では変わらない。選んだ側の値をその都度読み、順番に書く。列の途中から実行を再開するときは
  その位置に残した元の命令を使う。公開する値、呼出し、要求、停止命令を列に含めない。
  [ScriptBatches](../../lean/Yulang/ScriptBatches.lean) が条件を一度読む場合の等価性と、
  リストの表から取り出す列の内容を扱う。Rust の命令列の識別と一括退避は照合試験の範囲である。
- [LineCache](../../crates/yu-core/src/typeset/pdf/mixed/cache.rs) はページ配置前の
  字形と行分割を一世代保持する。本文書体のバイト列と順序、幅、縮尺、文字の枠、
  内容・書式・式の寸法・参照を含む段落の入力が一致し、かつ現在の残り予算内に
  収まる場合だけ再利用する。先頭と末尾から数えた同じ位置を候補とし、採用した行に
  今回の段落番号を付ける。失敗で消費した候補は次回計算し直せばよい。
  改ページ、脚注、番号解決、リンク、座標の出力、PDF の描画は毎回行う。
- [Lean の核](../../lean/Yulang/ManuscriptEdits.lean)の `rebind` は、形が一致するときの
  順序付き入力からの復元を示す。`rows_eq` は、記録した行と消費量がそのキーの正しい
  結果であるという条件で、候補の元の位置を問わず再計算と同じ段落番号・行・残量または
  失敗を得ることを示す。`rebuild_eq` は両者を合成し、今回の実行による履歴を含む
  任意の後処理について一括処理との等価性を示す。Rust が必要な依存を全てキーに含めること、
  命令列と抽象入力の対応、処理系や PDF ライブラリの正しさはこの証明の対象外である。
  実装との照合と計測は[検証記録](../verification/yumark-stages.md)を参照。

## 二段組みの論文と参照〔試作、2026-12-17〕

[原稿](../verification/yumark-journal.yum)は冒頭を全幅で組み、`\two_columns(22,20)`
から段間 22 pt、冒頭との間隔 20 pt で二段に切り替える。HTML は本文の順序を保つ。
切り替えは一回である。途中で全幅に戻る処理や、段幅を超えた図表の移動は含まない。
[仕様](../../spec/yumark.md)の決定と、原稿で変更できる書式を区別する。

### 記法と §6 の核

実行用の構文木から解決前の式へ移す際に、見出しは `heading` の三引数適用、
`\ref:step` は文字列への適用、`\author: 名前` はブロック文書への適用とする。
`[式]:eq[step]` の二引数はそれぞれ描画先を待つラムダである。後置名が左の引数より
後にあるため、射影上の先頭に幅ゼロの識別子を置き、名前の診断は原文の位置へ戻す。
見出しの題名をプログラムとして再解析する処理はない。局所定義と通常の関数を同じ経路で解決する。

見本の `lettering` は `str` と結合の辞書を持ち、数式の辞書を持たない。
`eq` は二つの文書をこの形式に描き、`eq_name` は二つ目に既に得た文字列を取る。
関数型を引数に持つ辞書の選択は今後の課題である。テンプレートは採番時に
`ref-text` で短い表示を指定できる。指定のないラベルには元の表示を使う。
見本の章節は ID がなくても採番し、参照先と目次には ID のあるものを登録する。
HTML と PDF は同じラベル表を引く。式専用のリンクは番号を取り出す前に種類を照合する。

§6 の解決済みの核では、これらは既存のラムダ、適用、スカラー、描画の辞書と
採番などの操作要求を組み合わせる。構文の射影、辞書を含む解決、Rust への対応を
この変更で証明したとは扱わない。

### 段の分割と字形

一段の幅で折り返した後、通常の段に収まる各接尾辞の最小段数と、右段の最良の
切れ目を末尾から計算する。左段の候補ごとに右段の結果を引き、残る段数を二で割って
切り上げたページ数、先のページの本文行数、最終ページの使用高の差の順で選ぶ。
同点では左段を先に埋める。冒頭の下だけは短い段を使い、脚注の高さも含めて計算する。
本文が N 行、一段に最大 C 行なら、通常の段は O(NC)、短い冒頭の左右の探索は
O(min(N,C)²)、分割用の補助領域は O(N) である。

数式の間隔は標準の Yulang プログラムで決める。通常の大きさでは二項演算子に
4/18 字、関係記号に 5/18 字、区切りの後などに 3/18 字を千分の一字に丸めて入れる。
先頭の負号は二項演算子に数えない。分数の子は別行から本文、本文から添字の順に
小さくする。根号内と分母では上付きを抑えるため、Asana Math では従来の
`sqrt(x^2+1)` も基本の根号に収まる。より背の高い分数で字形の切り替えを検査する。

[ColumnLayout](../../lean/Yulang/ColumnLayout.lean) は段番号からのページ番号、
段幅の切り捨て、冒頭と脚注のある左右の段の高さ条件、上下添字の不足分の最小性を
自然数で検査する。分割探索の最適性、実フォントの計測、PDF 出力は定理の範囲外である。

### 再現

リポジトリのルートで以下を実行する。見本の本文を
[数式の比較原稿](../verification/yumark-math-spacing.yum)に替える場合は
`yumark-journal.yum` の部分だけを差し替える。

```sh
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
bin=${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf
v=notes/verification
out=$(mktemp -d)
sed '/^\.\.\.$/q' "$v/yumark-math-script.yu" > "$out/paper.yu"
cat "$v/yumark-journal.yum" >> "$out/paper.yu"
m=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
j=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
k=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
"$bin" --map --flow "$out/paper.yu" "$out/paper.pdf" '𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫' "$m" "$j" --body "$k" > "$out/paper.json"
"$bin" --html "$out/paper.yu" "$out/paper.html"
python3 -B tools/census/yumark_preview.py "$out/paper.json" "$out/paper.pdf" "$out/preview.html"
python3 -B tools/census/yumark_journal.py "$bin" "$m" "$j" "$k"
echo "$out"
```

2026-12-17 の検査で、一行コマンド五つと従来の波括弧五つは同一の PDF を生成した。
原稿から紙面、右段から原稿への移動も Chromium で検査した。実行用のテストは
`cargo test -p yu-syntax --test quoted_documents` と
`cargo test -p yu-core --features syntax,pdf --test script_rows manuscript` で再現できる。

## 伸縮する記号と行列の組版

2026-12-17 の決定。PDF の標準テンプレートでは通常の括弧、絶対値、ノルム、行列の
左右を中身の高さに合わせる。総和・総乗の上下限は別行で上下、行内で右に置く。
積分はどちらも右に置く。行列は列ごとの中央で揃え、列数の違いを診断する。
根号は MATH の隙間に指定分を足し、残った高さのうち指定した割合を上に振る。
書体の接続長が共通の最小重なりを満たせない箇所では短い方を全部重ねる。

§6 の解決済みの核では、式を組む計算は従来どおり値と drawing::store の列になる。
同じ箱を平行移動して組む操作は BoxPlacement.Box.pair の範囲。上下限や行列の幅を
決める前に子を出現順に一度ずつ組む。組み直すのは箱の位置だけである。
根号の余りの配分と上下限の空きは整数の不等式として検査する。
フォントの読取、MathML からの変換、Rust の描画との対応はこの証明に含まない。

[標準テンプレート](../verification/yumark-math-script.yu)の `roots` を編集する。
`gap` と `right` は非負の 1/1000 em 単位、`share` は 0〜1000 の千分率である。
例えば既定の `{gap:0, share:500, right:50}` を `{gap:30, share:600, right:80}` に替えると、
上の隙間を 0.03 em 増やし、字形選択後に余った高さの 6 割を上に回し、右に 0.08 em 延ばす。

- 括弧は中身の上下端を含む範囲で数式軸に中心を近づける。見本では中心のずれを
  0.1 em まで許す。Asana Math の絶対値では、これで分数を囲うときに必要以上に大きな
  部品への切り替えを避けられる。
- 部品は反復回数を送りから割り算で求め、縮められる量に比例して重なりを配る。
  PDF の文字抽出には反復しない部品一つを使い、他は輪郭で描く。
- 行列はセルの箱を行の順に記録し、列の最大幅を求めてから配置する。入れ子は内側の
  セルだけを取り出して一つの箱に戻す。別行の `&` 揃えでは外側の属性付きセルだけを区切りに使う。
- `shift` は子一つの平行移動を表す。描画時は子の位置に移動量を足し、描画数は子から引き継ぐ。
  `BoxPlacement.radical_split` は根号の余りの保存、`limit_offset` は上下限の移動量の最小性、
  `fence_position` は両端を覆える高さでの軸への最短移動を示す。部品の選択と接続長は未証明。

[和文の見本](../verification/yumark-math-vertical.yum)を一枚の PDF にする。
上記のビルド後にリポジトリ直下で次を実行する。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >/tmp/vertical.yu
cat notes/verification/yumark-math-vertical.yum >>/tmp/vertical.yu
symbols='𝑑𝑖𝑛𝑥𝑦+−=0123456789√()∑∫|'
mincho=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
gothic=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
"$bin" --flow /tmp/vertical.yu /tmp/vertical.pdf "$symbols" "$b" "$mincho" --body "$gothic"
python3 -B tools/census/yumark_mixed_pdf.py "$bin" "$a" "$mincho"
```

従来の `mat(x,1;2,x)` の未対応の検査は、今回の決定に合わせて列の中心と行の基線の照合に変更した。
`mat(x,1;2)` では列数の診断と出力ファイルの保存を検査する。

## 添字の角の補正と伸縮部品の検算

2026-12-17 の決定。積分も文字も
[OpenType MATH の MathKernInfo](https://learn.microsoft.com/en-us/typography/opentype/spec/math#mathkerninfo-table)
に従う。通常の字形では下付きは基底の送りの直後、上付きはそこから斜体補正の分だけ右を出発点にする。
伸長字形では上下ともそこから斜体補正の分だけ左へ戻す。
上付きなら基底の右上と添字の左下、下付きなら右下と左上を見る。上下位置を確定後、
向かい合う二つの端の高さでそれぞれ左右の補正を足し、小さい方の和だけ移す。
単一の字形でない箱と、表のない角の寄与は 0 とする。各字形自身の基線と字号で読む。

§6 の核では、選択と配置の計算は整数、リスト、構造体と局所参照の範囲にあり、
字形を出力する操作の順と回数を変えない。フォント由来の整数を得る箇所は Rust に残る。
[MathStretch](../../lean/Yulang/MathStretch.lean) は計測後の非負整数を対象にする。
`first_fit` は候補の最初の適合と全候補の不足を区別する。
`connection` は二つの接続長の範囲、`expanded_sum` は追加部品の数と総寸法の関係を示す。
`assembly` は初期の部品列で届くか反復で高さを増やせるとき、各伸縮部品を同数だけ
追加する最小回数、全継ぎ目の縮められる範囲と、選んだ回数での最小の到達高さを示す。
接続長が各部品の送り以内の通常の書体を想定する。Rust の読取り、Yulang への変換、
描画された輪郭の位置や衝突の有無は証明に含まない。

**計測表。** 添字 18 が指す四つ組の直前の一語に、角の補正表の先頭位置を格納する。
この表は伸縮用の候補を含めた字形番号から引く。参照位置は書体の先頭を 0 とする。
各字形の参照先には基線から上向きを正にした上下端、右上・左上・右下・左下の
各表の位置がある。字形や角の位置 0 は補正なし。各角の表は境界数 n、昇順の境界 n 個、
補正値 n + 1 個を持つ。境界に等しい高さには次の区間を使う。
基線をまたがない字形は符号付きの端を記録する。数式軸に合わせて移動した積分も、
移動後の字形の基線から高さを測る。単位は 1/1000 em。添字側はその字号で丸める。

**検算。** [見本](../verification/yumark-math-kern.yum)の `f_j` では STIX Two Math の
送り 577 から右下の 199 と左上の 143 × 0.70 を丸めた 100 を引き、278 の位置に配置する。
`z^y` は二つの照会位置が異なる区間にあり、右上は −6 と 25 のうち −6 が効く。
別行の積分では STIX の斜体補正は 540、Asana Math は 307。旧版 `95b763e5e` は
伸長字形にも通常の文字と同じ補正を加えていた。実測後のユーザー決定により、
行内と別行の両方で伸長字形の二重補正を外し、対応する二つの座標テストを改めた。
左端より左に出る水平位置は 0 に制限する。
デバイス別の画素補正と可変フォントの軸指定は扱わない。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >/tmp/kern.yu
cat notes/verification/yumark-math-kern.yum >>/tmp/kern.yu
"$bin" --layout /tmp/kern.yu /tmp/kern.pdf '𝑓𝑖𝑗𝑣𝑥𝑦𝑧+012∫' "$b"
python3 -B tools/census/yumark_math_pdf.py "$bin" "$a" "$b"
python3 -B tools/census/yumark_mixed_pdf.py "$bin" "$a" "$mincho"
```

## 短いアクセントと罫線

2026-12-17 の決定。§6 の核への対応は `sqrt` と同じで、引数は一度だけ原稿順に評価し、
`math` の値を包む。追加の辞書や捕捉境界はない。文字列の組み立てと配置の計算は
既存の構造体、整数、リスト、描画操作に帰着する。書体の測定、HTML と PDF への変換、
実装と核との対応は証明の対象外である。

原稿中の `hat`、`tilde`、`arrow` は U+0302、U+0303、U+20D7 を一つ置く。
`dot` は中点である。MathML の `mover`、`munder` に渡す属性は出力側の固定した組合せだけを許す。
結合記号は直前の `>` と一書記素になるので、PDF 側は印を表すトークン全体を照合する。
HTML では伸縮用の字形がない書体でも横線を式全体に渡すため、対応ブラウザでは CSS の罫線を使う。

計測表の字形寸法の二語前が装飾用の表を指す。先頭から `AccentBaseHeight`、
上線と下線の隙間・太さ・外側の余白、三記号のスロット（欠落は −1）を置く。
その後に字形ごとの上の接続点（欠落は符号付き32ビット整数の最小値）と
伸長字形かどうかを対にして並べる。記号用のスロットは既存の文字や部品の後に追加する。
欠落はその記号を使ったときに診断する。短い記号を置くときは基底の高さが
`AccentBaseHeight` を超えた分だけ持ち上げ、左右は両者の接続点を合わせる。
接続点がないときは送り幅と斜体補正の和の半分、複合式では箱幅の半分を使う。
上線・下線は Yulang が式の幅に合わせて描く。横方向の部品合成や
`flac`、`dtls`、`ssty` による字形の置換は今回の範囲に含めない。

### 別行の積分の比較

同じ書体で `integral_0^1 x d x` を組み、PDF の各字形の原点を MuPDF で取り出した。
積分記号から数字までの水平距離を基準字号で割り、上限、下限の順に em で示す。
Typst 0.15.1 の[字形の送り](https://github.com/typst/typst/blob/v0.15.1/crates/typst-layout/src/math/fragment/glyph.rs)
と[右添字の計算](https://github.com/typst/typst/blob/v0.15.1/crates/typst-layout/src/math/scripts.rs)、
[アクセントの位置](https://github.com/typst/typst/blob/v0.15.1/crates/typst-layout/src/math/accent.rs)を参照した。

| 書体 | 95b763e5e | 修正後 | Typst 0.15.1 | LuaLaTeX + unicode-math |
|---|---|---|---|---|
| Latin Modern Math | 1.590, 0.999 | 0.999, 0.408 | 0.999, 0.408 | 0.999, 0.408 |
| New Computer Modern Math Book | 1.449, 0.999 | 0.999, 0.549 | 0.999, 0.549 | 0.999, 0.549 |
| STIX Two Math | 1.572, 1.032 | 1.032, 0.492 | 1.032, 0.492 | 1.032, 0.492 |
| Asana Math | 1.307, 1.000 | 1.000, 0.693 | 0.768, 0.461 | 0.768, 0.461 |

Asana Math は通常の積分記号で書体の最小高に届く。Yumark は別行で一段大きい
字形を選ぶため、比較対象と送り幅が異なる。この測定は横位置だけの比較である。

[Latin Modern Math](https://ctan.org/pkg/lm-math) が入った TeX 環境での再現例。
必要なのは OpenType の書体ファイルで、組版時に TeX を起動しない。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > /tmp/accents.yu
cat notes/verification/yumark-math-accents.yum >> /tmp/accents.yu
"$bin" --layout /tmp/accents.yu /tmp/accents.pdf '𝑥𝑦𝑣𝑓𝑑+∫012' "$(kpsewhich latinmodern-math.otf)"
"$bin" --html /tmp/accents.yu /tmp/accents.html
```

## 複数行の導出を一つの式として扱う

2026-12-17 の決定。§6 の核では各セル内の埋め込みを従来どおり原稿順に一度評価して
`math` の値を作る。導出の名前は識別子の参照を生成しない。組版時には各セルの箱を一度測り、
共有する左幅、関係記号前の空き、右幅を求める。行の列を一つの箱にしてから一回だけ
採番の判定を行う。従来の行別の採番や改ページは通常の `$$` に残す。
[BoxPlacement](../../lean/Yulang/BoxPlacement.lean) の `aligned_cells` は左右の幅が
各列の上界なら右セルの始点が全行で同じことと右端の収まりを、
`split_center` は次の行を重ねたときの隙間、高さ、中心と数式軸のずれの上限を示す。
フォントの輪郭、採番操作や実装と核の対応はこの二つの補題に含まれない。

[検算用の原稿](../verification/yumark-derivation.yum)では、3 行と 2 行の計算を
一つずつの別行式として参照する。見本のテンプレートでは上下の箱の間を 0.4 em とし、
数式軸に中心を合わせる。HTML は外側のグリッドに番号を一つ置き、内側のグリッドで
各行を揃える。行列のセルはこの位置合わせの対象に含めない。
[参照の回帰](../../tools/census/yumark_references.py)で、無名の導出、行中の行列、
行ラベルの混在、1 ページに収まらない導出も検査する。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > /tmp/derivation.yu
cat notes/verification/yumark-derivation.yum >> /tmp/derivation.yu
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
"$bin" --map --flow /tmp/derivation.yu /tmp/derivation.pdf '𝑥𝑦𝑎𝑏𝑐+−=0123456789√()' \
  "$(kpsewhich latinmodern-math.otf)" /usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf \
  --body /usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf > /tmp/derivation.json
"$bin" --html /tmp/derivation.yu /tmp/derivation.html
```

### 関係記号の計測

§6 の核では従来の記号と同じ定数断片で、辞書・埋め込みや評価回数に変化はない。
数式の出力は MathML のテキストなので、演算子の字形を選ぶときとセル先頭の空きを測るときに
同じ対応で記号に戻す。例えば `x &< 1` の右セルは `<mo>&lt;</mo>` で始まり、
印刷する記号は関係記号 `<` 一文字である。タグの解析より先に戻すと区切りと区別できない。

### 自動の揃え位置とコメント

2026-12-17 の決定。§6 の核では行の左右に分ける前後で、埋め込みを含む因子の列は
同一である。明示の指定を先に調べ、省略した複数行の式に限り、通常の因子と分数を
順に読み、最上位の関係記号の直前で切る。分割後も左右の順に一度ずつ処理する。
コメントは構文木に範囲を保ち、名前解決・型と行の推論・描画の前に除く。コメントで
連続する本文を分割すると結合の辞書を余分に呼び得るため、一つの葉に保つ。
印刷時には原稿の飛び越した範囲を反映する。既存の位置合わせの補題が扱うのは
左右に分けた後の幅であり、字句の分類や省略した印の復元は実装との照合を要する。

[位置合わせの補題](../../lean/Yulang/BoxPlacement.lean) の `aligned_fold` では
解析済みの因子列に対し、コメントを読み飛ばしながら順に状態を更新する結果と、
コメントを除いて関係記号の直前で分け、左、右の順に同じ操作を行う結果が一致する。
状態は実行の履歴を含んでもよい。Rust の因子の読み取りやコメント範囲の決定自体は
仮定するモデルであり、§6 の未証明項目は減らない。
[検算原稿](../verification/yumark-derivation.yum)で明示の揃え位置を省き、
行コメントとブロックコメントを加えた結果を、変更前の `cbb4daeb1` と比較した。
上の手順で得た PDF のバイト列は一致した。

この変更の検査には以下を用いた。Rust の対象テストで 915 件が成功し、
実行対象から外れている 11 件は含めない。Clippy は警告を残して成功した。
Lean の補題は公理監査で `propext` と `Quot.sound` のみに依存した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-syntax --test quoted_documents
cargo test --locked -p yu-syntax --lib yumark:: -- --test-threads=4
cargo test --locked -p yu-core --features syntax,pdf --lib --test typeset --test pagination \
  --test script_rows --example math_pdf --example math_metrics -- --test-threads=4
cargo clippy --locked -p yu-syntax -p yu-core --features yu-core/syntax,yu-core/pdf --lib --example math_pdf --no-deps
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
math=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
body=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
python3 -B tools/census/yumark_references.py "$bin" "$math" "$body" /usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
python3 -B tools/census/yumark_mixed_pdf.py "$bin" "$math" "$body"
```

## 場合分け、行列、本文、長い式（2026-12-17、持ち主の決定）

[Typst の場合分け](https://typst.app/docs/reference/math/cases/) の行と列、
[行列](https://typst.app/docs/reference/math/mat/) の区切り、
[数式内の文字列](https://typst.app/docs/reference/math/) を参考にする。
囲みの種類は短い名前で指定する。長い式では
[amsmath §3.3](https://www.latex-project.org/help/documentation/amsldoc.pdf#page=8)
の左・中央・右の配置を使い、最終行だけ番号の幅と空きを引く。

§6 の核では既存の math の構築に帰着する。各セルの埋め込みを原稿順に一度ずつ
評価して文字列断片を連結する。引用符内は定数で、名前解決も effect の要求も増えない。
条件の欠けた箇所には計算を追加しない。書体の計測と描画には同一の字形列を使う。
Yulang が行を箱にし、組版器は段幅を決めてから横位置を与える。
長い式は最終行に基準線を置く一個の分割不能な物体として改ページに渡す。
BoxPlacement で整数上の空きと基準線の不変条件を検査する。構文からの変換、
字形計測、浮動小数点での描画と核の対応はこの補題の範囲外である。

### 同じ原稿で二つの出力を検査する

[場合分けから三乗の展開までの原稿](../verification/yumark-ams.yum)は
[標準テンプレート](../verification/yumark-math-script.yu)の末尾に置く。
数式用には Latin Modern Math、本文には IPAex 明朝とゴシックを使用した。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
math=$(kpsewhich latinmodern-math.otf)
mincho=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
gothic=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu >paper.yu
cat notes/verification/yumark-ams.yum >>paper.yu
"$bin" --html paper.yu paper.html
"$bin" --map --flow paper.yu paper.pdf '𝑥𝑦𝑎𝑏𝑐𝑑𝑒𝑓+−=0123456789≤≥<>√()[]{}|‖' \
  "$math" "$mincho" --body "$gothic" >paper.json
python3 -B tools/census/yumark_ams.py "$bin" "$math" "$mincho" "$gothic"
```

印刷では入口ファイルの構文木から数式の文字列リテラルを集める。本文用の各書体で
同じ文字列は一度だけ計測し、Yulang 側で書体番号と内容から二分探索する。
添字の倍率は計測値と描画の両方に掛ける。本文書体を受け取らない試し刷りの
`--layout`、別ファイルだけにある文言、実行中に組み立てた未計測の `mtext` は
この経路では扱えない。HTML の文字列はブラウザーが組む。

2026-12-17 に [回帰検査](../../tools/census/yumark_ams.py)で添字と本文の書体と寸法、
空白の保持、一段と二段での各行の座標、番号と間隔、行別ラベルの拒否を確認した。
標準の A5 で全角28字が先頭行なら収まり、番号付きの最終行なら空きの不足を診断する。
`--map` は長い式の各行と番号から同じ原稿範囲を引ける。

## 波括弧、注記、演算子と枝番号（2026-12-17、持ち主の決定）

横方向の組み立てに書体の MATH テーブルを使う。Rust が字形の候補と部品の
接続幅を供給し、Yulang 側で繰り返す個数、接続部の重なり、注記の位置を決める。
注記は添字の大きさで組み、演算子名は本文の立体で組む。通常の文書と同じく
HTML は MathML、印刷は測定済みの箱を出力する。

§6 の核で新たな effect は要らない。数式は従来の math の構築に帰着し、
波括弧の本体と任意の text、矢印の上と下を原稿順に一度ずつ評価する。
空の引数を補う計算は発生しない。枝番号のある表では Yulang の numbering
に親の番号を一つだけ要求し、各行を個別の表示式にする。前方参照の解決は描画後の
索引を使い、行の再評価を伴わない。整数上での中央配置と領域の分離を
BoxPlacement で検査する。Rust の書体の読み取りと MathML の変換は証明外である。

記法の比較には Typst 0.15.1 の `typst-library/src/math/underover.rs` と
`op.rs`、親と行の採番には `amsmath.sty` の `subequations` を参照した。
Yumark で採用した引数順と省略の規則は[仕様](../../spec/yumark.md)に従う。

### 注記と枝番号の検算

[原稿](../verification/yumark-annotations.yum)を標準の組版スクリプトの末尾に置く。
以下はリポジトリ直下から実行する。自動検査は Python の pypdf と mutool を使う。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
math=$(kpsewhich latinmodern-math.otf)
asana=/usr/share/fonts/opentype/asana-math/Asana-Math.otf
stix=/usr/share/fonts/opentype/stix/STIXTwoMath-Regular.otf
mincho=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
gothic=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
python3 -B tools/census/yumark_annotations.py "$bin" "$math" "$asana" "$stix" "$mincho" "$gothic"

out=$(mktemp -d)
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > "$out/paper.yu"
cat notes/verification/yumark-annotations.yum >> "$out/paper.yu"
"$bin" --map --flow "$out/paper.yu" "$out/paper.pdf" '𝑥𝑦𝑎𝑏𝑐𝑑𝑒𝑓𝑔𝑖𝑛𝑡𝑢𝑣𝑤𝑧+−=0123456789≤≥<>√()[]{}|‖' \
    "$math" "$mincho" --body "$gothic" > "$out/map.json"
"$bin" --html "$out/paper.yu" "$out/paper.html"
```

2026-12-17 に三書体で、波括弧と矢印の文字抽出、注記と添字の座標、親と行の
参照先を検査した。27 行の組では `(1z)` の次の `(1aa)` を最終ページで参照でき、
親のリンクは先頭ページを指した。HTML では伸縮記号を含む数式に STIX Two Math を
優先し、Chromium で六項の和を覆う長さを確認した。書体は HTML に埋め込まないため、
閲覧環境によって伸縮の結果は変わる。演算子名には数式内の本文と同じ事前計測の制限がある。

Lean の `BoxPlacement.annotation_inset`、`annotation_clearance`、`horizontal_join` は
`lake build --wfail` と `lake env lean --trust=0 Audit.lean` を通し、三補題の依存公理は
`propext`、`Classical.choice`、`Quot.sound` に限られた。

## 独立した式の中央揃え、任意番号、説明文（2026-12-17）

[仕様](../../spec/yumark.md) と [見本](../verification/yumark-equations.yum)。
`gather` の各行は中央揃えの一セルとなる。関係記号から二セルに分ける処理を
通常の行区切りに限る。紙面では二セルの行だけで左右の最大幅を求める。
HTML では説明文を同じグリッドの全列にまたがらせる。印刷時は一段落として数え、
途中と直後の改段を禁止する。ラベルの索引も同じ段落数を使う。

統合推論 §6 では数式中の各埋め込みを原稿順に一度評価する。`gather` は
既存の `math` の構築、説明と任意番号はテンプレートの関数適用に帰着する。
自動の番号を持つ行だけが `numbering::step` を要求し、任意番号と非表示の行は
要求しない。枝番号では従来どおり親が一度だけ要求する。行の再配置で要求を再送しない。
描画命令列と Rust の段落番号の対応は実行検査の範囲であり、Lean での証明は含まない。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
math=$(kpsewhich latinmodern-math.otf)
mincho=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
gothic=/usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
python3 -B tools/census/yumark_equations.py "$bin" "$math" "$mincho" "$gothic"
out=$(mktemp -d)
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > "$out/paper.yu"
cat notes/verification/yumark-equations.yum >> "$out/paper.yu"
"$bin" --html "$out/paper.yu" "$out/paper.html"
"$bin" --flow "$out/paper.yu" "$out/paper.pdf" '𝑥𝑦𝑧𝑎𝑏+−=0123456789()' "$math" "$mincho" --body "$gothic"
```

### 段幅に応じた別行式の折り返し（2026-12-17、PDF）

対象と優先順位は [Yumark の仕様](../../spec/yumark.md)「別行式の自動折り返し」に従う。
[二段組みの見本](../verification/yumark-wrapping.yum) は二乗の展開に通常のラベルを付け、
三乗の展開には式の冒頭で名前を付けた。いずれも著者による改行位置の指定はない。

1. [印刷用テンプレート](../verification/yumark-math-script.yu) の `math_parts` は、
   最外の `mrow` の子を閉じるときに、直前の種類で単項と二項を区別する。
   候補の位置で左側の箱を確定し、直前の空きと演算子の種類を次の箱に添える。
   `display wrap` は、折らないときの箱と、それと同じ字形を参照する各部分の箱を渡す。
   受け手は全幅と部分幅の和（空きを含む）、描画する印の総数が一致することを検査する。
2. 段の幅と式番号の送り幅が確定した時点で、収まる式には元の箱を使う。
   収まらなければ [equations.rs](../../crates/yu-core/src/typeset/pdf/mixed/equations.rs) が
   接尾辞ごとに最良の次の切れ目を一つ記録する。式は千分の一 em で測る。
   部分列の末端と先頭の差を本文書体の単位に換算し、切り上げてから残り幅と比べる。
   数字と一字分を引くのは末尾まで取った候補だけである。
3. 残りの式から先頭の部分を取り除いても必要な行数は増えない。
   そこで一行に入る最長の候補から短くして、残りの行数が増えたら止める。
   部分の数を n、実際に比較する候補数を合計 k とすると、時間は O(n + k)、作業領域は O(n)。
   極端に多くの小さな箱が一行に入ると k は二次になり得る。各候補の幅は累積値から求める。
4. 採用した行の高さを `multline` と同じ手続きで積み、一つの段落として改段・改ページに渡す。
   各行の描画と原稿位置の記録は同じ座標を使う。各行の参照元は式全体の原稿範囲である。

統合推論の第6節では、原稿の埋め込みと描画関数、`numbering::step` は従来の適用と要求に帰着する。
候補探索はその結果の有限な箱列を入力とし、埋め込みや採番を再実行しない。
改行の最適性と PDF の座標は実行検査の対象で、Lean の健全性定理の結論には含まれない。

上の `math_pdf` とフォントの設定で再現できる。

```sh
sed '/^\.\.\.$/q' notes/verification/yumark-math-script.yu > "$out/paper.yu"
cat notes/verification/yumark-wrapping.yum >> "$out/paper.yu"
"$bin" --map --flow "$out/paper.yu" "$out/paper.pdf" '𝑥𝑦𝑧𝑎𝑏𝑐𝑑𝑒𝑓+−=0123456789()' "$math" "$mincho" --body "$gothic" > "$out/map.json"
python3 -B tools/census/yumark_ams.py "$bin" "$math" "$mincho" "$gothic"
python3 -B tools/census/yumark_equations.py "$bin" "$math" "$mincho" "$gothic"
cargo test --locked -p yu-core --features syntax,pdf --lib typeset::
cargo test --locked -p yu-core --features syntax,pdf --example math_pdf
```

Latin Modern Math と IPAex で、左段は二行、右段は三行になり、各最終行と番号の間は 11 pt。
一枚の PDF に二つの参照リンクがある。通常の短い式、一括番号の式、分数、明示した揃え、
行内式の比較用原稿では `946633fc8` と描画の trace（ファイル名を除く）と配置座標が一致した。
六つの箱について、境界の種類 32 通り、幅 23 通り、予約幅 4 通りの計 2,944 条件で
全分割と照合し、解の有無と最適な切れ目が一致した。

## 字数と行数で決める版面〔試作、2026-12-18〕

[仕様](../../spec/yumark.md#和文の版面確定横書きの論文テンプレート)に従い、
[Yulang のテンプレート](../verification/yumark-article/frame.yu)が寸法と余白を計算する。
紙面指定 `paper` のノンブル位置の後に、任意で `grid E A W H T` を渡す。
`E` は本文の字号、`A` は基線より上の割合（千分率）、`W H` は版面全体の幅と高さ、
`T` は行頭の開き括弧を詰めるかを表す。寸法は整数 pt。紙面と四方の余白も従来どおり渡し、
計算結果との整合を検査する。小数の余白から幅を引き直してフォント単位に切り捨てると、
ぴったり入る一字が落ちることがある。そこで版面幅から直接、段幅と字下げ後の行長を求める。

通常の文字は一字の枠を基準とし、実際に使う字形の上下をフォントごとに記憶する。
字形の位置補正と倍率は出現ごとに適用する。行に属する字形だけを調べ、行の上下を別々に広げる。
数式や表には個々の箱の寸法を使う。組版後に埋めるページ番号の領域には従来の書体の上下を確保する。
`grid` を省略した原稿では通常の文字にも従来の書体の上下を使う。

開き括弧の左の半字は、改行候補の先頭でだけ幅から引く。既存の `Advance.pad` に同量を加えるため、
前の部分と同じ行に入るときの累積終端は変わらない。描画時には確定した行頭の字形の原点と送りを
同じ量だけ減らす。段落の字下げと別行式の配置は、Yulang 側の `article_block` が区別する。

[ArticleFrame](../../lean/Yulang/ArticleFrame.lean) は整数単位で余白の決定条件、二段の右端、
通常行の収容数、基準行数が入る場合に各基線間隔が満たす必要条件、開き括弧を詰めた累積幅と
描画幅の等式を示す。行高には `BoxPlacement.span_minimal` を用いる。フォント計測、
実数からの丸め、Rust の実装との一般の対応はこの証明に含まない。
[検算記録と再現手順](../verification/yumark-article/README.md)に実際の PDF の照合範囲を記す。

## 数式の組版処理を一か所で実行する〔試作、2026-12-18〕

[論文テンプレート](../verification/yumark-math-script.yu)の `output_as` で
`compose_math` を一度設置する。行内式、別行式、揃え位置の左右、折り返し候補、
校正紙の各箇所は非公開の `math_job::shape` を要求する。入力は書体の四つの設定値、
数式の階層、MathML、折り返し候補の要否。応答は箱の五つの項目と候補列。
公開の `layout` は単体でも呼べるように従来どおり直接組む。

`math_parts` は要求を受けた時点で一度実行する。外側の `emit` が `drawing::store` の
たびに命令を書いて新しい番号を返す。応答を得たら継続に同じ shallow handler を設置し直す。
同じ式が二度現れたときも命令の順序と番号を保つ。失敗時に後続の命令を出さない。
また、MathML の初期フレームは常に合成した `mrow` である。入力の閉じタグには親が必要なので、
最後にこの一つだけが残ったときは `finish_row` に直接渡せる。

[`MathRequests.shared`](../../lean/Yulang/MathRequests.lean) は有限の処理列について、
この再設置の等式を満たす実行が直接呼出しと一致し、逆も成り立つことを示す。
状態、順序付きの出力、成功値または失敗を観測する。後続の要求は前の返答に依存してよい。
要求の処理自体が同じ要求を再発行せず、成功時に一度だけ再開する範囲を扱う。
個々の MathML 変換、フレームの不変条件、Rust によるコンパイルと VM との対応は
この補題の対象外。[計測と検算](../verification/yumark-stages.md)に実装での照合を残す。
