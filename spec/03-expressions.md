# 章3 式

状態の凡例は [README](README.md)。この章は式の骨格を扱う。**pattern は [章3b](03b-patterns.md)**、effect と handler の意味は章5 に回す。
`do` / `sub` / `return` / `for` / `last` / `next` / `redo` / `$x` / `&x` は、制御構文として別にまとめる（章3c）。
Yuami は式指向で、ここに出る構文はほとんどが式として値を持つ。

## 3.1 literal　〔数値型は確定、他は仮採用〕

```yuami
1            // integer
1.5          // float
"hello"      // string
true         // bool
()           // unit
(1, "x")     // tuple
[1, 2, 3]    // list
{x: 1, y: 2} // record
```

- 波括弧の読み分け（確定, 2026-11-04）: 先頭が名前で、`,` が付いたら record、それ以外は block。
  理由は、`;` は式の意味を変える（文の区切り）が `,` は変えないため。
  field が 1 つの record は末尾に `,` を付けて `{x: 1,}` と書く。`{x: 1}` は block（値は `x: 1`、つまり `x 1` の application）。
  値を省略した field（`{x, y}` は `{x: x, y: y}`）を認める。1 つだけなら `{x,}`。`{x}` は block で、値は `x`。
  spread だけが入った波括弧（`{..rest}`）は record（確定, 2026-11-07。spread は文としては意味を持たない）。

```yuami
{x: 1, y: 2}     // record
{x: 1,}          // field が 1 つの record
{x, y}           // {x: x, y: y}
{x,}             // {x: x}
{x: 1}           // block（x: 1 は application）
{x}              // block（値は x）
{}               // 空の record
{;}              // 空の block（値は unit）。`()` と書いてもよい
```

- list は spread を持つ: `[1, ..xs, 3]`。record も spread を持つ: `{x: 1, ..rest}`。
- 一つの record 式に直接書ける spread は 1 個までとする。明示した field の有無や順によらず、`{..a, ..b}` と `{..a, x: 1, ..b}` は 2 個目の `..` で構文エラーになる。
  入れ子の record 式は別々に数えるため、`{..a, child: {..b}}` は書ける。list 式にはこの個数制限を適用しない。
  〔確定、2026-12-14〕 出典: ユーザーの言語設計判断（record 式ごとの spread の個数と検査段階）。
- **list の spread の対象は、list に限らず、任意の `Fold` を実装した値**（確定, 2026-11-06）。`[0, ..(1..10), 11]` のように、range や、ユーザー定義の `Fold` の値を直接 spread できる。spread は、その値を走査順に辿って、要素を新しい list へ入れる。`for`（章3c.1）と同じ `Fold` の role 解決・辞書・effect を使うので、走査が起こす effect は、その式の effect 行に載る。無限の `Fold` を spread すると、構築は終わらない（`for` と同じ）。式は書いた順に評価される（上記）。

- 文字列は `"..."` で、`\n` などの escape と `\u{1F600}` の Unicode escape を使える。`"""` で囲んだ複数行の文字列もある。
- `\` は、必ず直後の 1 文字（`\u{...}` ではその全体）と組になる。`\"` は引用符そのものを表し、文字列を閉じない。
  `"a\"b"` は `a"b`、`"\"a\""` は `"a"` を表す。`"""` で囲んだ文字列、文字列のパターン、`rule { ... }` の中の文字列でも同じ。
  閉じる引用符まで `\` で打ち消した `"a\"` は、閉じていない文字列として構文エラーになる。
  〔確定、2026-12-31〕 出典: ユーザーの判断（`"a\"b"` を読めるようにする）、`main:crates/parser/src/string/parse.rs`（Y2 の同じ規則）。
- `str` 同士の `<` と `>` は Unicode スカラー値の辞書順で比較する。片方がもう片方の真の接頭辞なら短い方が小さい。
  正規化は行わない。`"a" < "b"` と `"é" < "é"` はどちらも `true` になる。
  〔確定、2026-12-15〕 出典: ユーザーの言語設計判断（文字列の大小比較）。
- 標準 Prelude の `x >= y` と `x <= y` は、`<`、`>` と同じ優先順位の中置演算子。
  左右の式を順に一度ずつ評価し、得た値についてそれぞれ `x > y or x == y` と
  `x < y or x == y` を計算する。浮動小数点数の比較では、片方でも NaN ならどちらも `false` になる。
  〔確定、2026-12-30〕 出典: ユーザーの言語設計判断（標準の `>=` と `<=`）。
- 複数行文字列の字下げ（確定、2026-11-04、2026-12-26 のユーザー決定）:
  - 開きと閉じには同じ個数の `"` を三つ以上使う。1 行だけでもよい。
  - 開きの直後の改行と、閉じだけの行の直前の改行は値に含めない。
    内容のうち空白だけの行は字下げの判定から除き、空行として残す。
  - 閉じの `"""` が**行頭（字下げのみ）に来る**ときは、その字下げを基準にして空行以外の各行から取り除く。
  - 閉じの `"""` が行頭に来ない（最後の行の末尾に付く）ときは、空行以外の各行のうち、一番小さい字下げを各行から取り除く（ブロックとして読む）。

```yuami
my a =
    """
    line1
      line2
    """                  // "line1\n  line2"（閉じの字下げ 4 を取る）

my b = """
    line1
      line2"""          // "line1\n  line2"（最小の字下げ 4 を取る）
```

  - 閉じ `"""` が行頭にあるとき、空行以外の内容の行にその字下げより浅いものがあればエラー（確定, 2026-11-04）。

- 式の埋め込みは `%{式}` で、値を `Display` role で文字列にする（確定, 2026-11-04）。`%` と `{` の間に Rust 風の書式指定を置ける。

```yuami
"hello %{name}"
"hex = %x{255}"          // 16 進
"%8.3{text}"             // 幅 8、最大 3 文字
"%*>8{side}"             // fill `*`、右寄せ、幅 8
"%+#08x{255}"            // "+0x000ff"
```

  書式の並びは `%[[fill]align][sign][#][0][width][.precision][kind]{式}`（`kind` は `?` `x` `X`）。詳細は main の `web/docs/ja/reference/strings.md` が素材で、`str` の API は標準ライブラリの章で扱う。

- 数値 literal は桁区切りの `_`（`1_000_000`）、`0x` `0b` `0o` の進数、指数（`1e3`、`1.5e-2`）、小数を書ける。`1.` や `.5` のような省略形は書けない（`1.foo` が method 呼び出しと紛れるため）（確定, 2026-11-04）。

- `int` は**任意精度**、`1.5` のような小数 literal は `float`（確定, 2026-11-04）。
- **`float` は IEEE 754 binary64**（確定, 2026-11-06）。小数 literal は、有限の範囲内なら最近接・偶数丸めで `float` の値になる。丸めた結果が有限なら受理され（`1.7976931348623158e308` は最大有限値に丸まる）、**無限大へ溢れる literal（`1.0e309` など）は静的にエラー**になる（確定, 2026-11-06）。無限大が欲しいときは、名前のついた定数を使う。厳密な値が欲しいときは、有理数の型 `rat` を使う。
- **数の変換と除算**（確定, 2026-12-13, ユーザー決定。旧 `main:web/docs/ja/reference/std/num.md` の整数の除算を引き継ぐ）。`1 / 2` は正確な有理数を返す。整数・有理数のゼロ除算は回復不能なエラーで、effect は発生しない。`float` を要求する箇所では整数・有理数を binary64 に最近接・偶数丸めで変換する。演算や cast で有限範囲を超えて溢れた場合は IEEE 754 の符号付き無限大になる。literal 自体の静的検査は上記のままとする。

出典: `main:notes/design/yulang-language-report.md` §6.1
`float` の精度と string の書式は、型と標準ライブラリの章で扱う。

## 3.2 名前・path・field　〔`x.foo::bar` は確定、他は仮採用〕

```yuami
x
std::data::list::map
p.x
xs[0]
```

- 単純な名前は、字句的な local、module scope、`use` で入れた名前の順に探す。
- `a::b` は module path。
- 存在しない field を読む（`{x: 1}.y`）のはコンパイル時の型エラーで、実行時エラーにはしない（確定, 2026-11-04）。
- `p.x` は field selection、または method。まず receiver の型に結びついた field と method を探し、次に role の method と effect 行の method を探す。
- `xs[0]` は index で、`xs.index 0` のように field selection と application に落ちる。`[ ]` は `Index` role の `index` への糖衣で、`Index` を実装した型なら何でも使える（list・map・`str` など）。
  list の index が有効なのは `0 ≤ i < length` のときだけで、**負の index は無効**である（末尾相対にはしない。確定, 2026-11-06）。`[10, 20][-1]` は有効な位置を指さない。無効な index（負、空の list、上限以上）での読み出しはプログラムを異常終了させる。範囲外アクセス自体は effect 行に何も加えない。`catch` で捕捉できず、`wrap` で `result` に変換できない。対象や添字の式を評価するときの effect は通常どおり残る。
  この規則は旧 `index_err::out_of_range` の扱いを置き換える（確定、2026-12-13、ユーザーの決定。章4.6 の読み出し失敗も同じ異常終了になる）。
  `xs [0]` と空白を空けると、`xs` に list literal `[0]` を適用する裸 application になり、index にはならない（`f(x)` と `f (x)` の区別と同じ。確定, 2026-11-04）。
- `std::data::list::view_raw` は `list 'a -> list_view 'a`。空なら `empty`、1 個なら `leaf x`、
  2 個以上なら `node(left, right)` を返す。左は先頭から長さの半分（端数切り捨て）、右は残り。
  例えば `[1,2] + [3]` も `[1] + [2,3]` も `node([1], [2,3])` になる。左右で要素型を共有する。
  （宣言は Y2 `a58eefc31:lib/std/data/list.yu`、分割規則は 2026-12-16 のユーザー決定、確定。）
- `x.foo::bar` は「`foo::bar` を `x` に適用する」method の糖衣（`foo::bar x`）で、field を取ってから path を進む意味ではない（確定, 2026-11-04）。
  field を取ってから path を進みたいときは `(x.foo)::bar` と括弧で包む。同名の method が複数あるときに、path で指定して呼ぶ用途が想定される（用途は推測）。

出典: `main:notes/design/yulang-language-report.md` §6.2、`main:web/docs/ja/reference/modules.md` §Dot selection

## 3.3 application　〔仮採用〕

呼び出しの形は 4 つあり、**どれも同じカリー化された application に落ちる**。違うのは表記と結合の仕方だけ。

```yuami
f x y            // ((f x) y)    ML 風: 空白で並べる
f(x, y)          // ((f x) y)    C 風: callee と ( の間に空白がない
x.method y       // ((x.method) y)
f: body          // body 全体を 1 つの引数にする
```

- `f()` は空の引数リストではなく、unit `()` を 1 つ適用する（確定, 2026-11-04）。引数なしの関数という概念はなく、副作用や遅延が欲しいときは unit を受ける関数で書く。`hello` と `hello()` は別物。

```yuami
my hello () = "hi"
hello()          // 呼ぶ
hello            // 関数そのもの（呼ばれない）
```

- **C 風の呼び出しの名前つき引数は、先頭に置く 1 つの record の略記**（確定, 2026-11-26, ユーザーの決定「先にしましょう」）。`f(...)` の引数リストに `name = expr` を書くと、名前つきのものをまとめた record を作り、**位置引数より先に**渡す。`f(x = 1, 2)` は `f({x: 1,}, 2)`、つまり `f {x: 1,} 2`（field が 1 つのときの末尾の `,` は 3.1）。
  - 名前つき引数が散らばっていても、record は 1 つにまとめる。field は書いた順に並ぶ。`f(2, x = 1, y = 3)` は `f({x: 1, y: 3}, 2)`。渡す位置は record が先でも、**評価は引数を書いた順**（左から右）のまま。この例では `2`、`1`、`3` の順に評価する。
  - 先に置くのは、部分適用とパイプラインで形が変わらないようにするため。`my g = f(x = 1)` は record だけを渡した関数で、あとで `g 2` と呼べる。`xs | map(f = g)` と `map(f = g, xs)` は、どちらも `map {f: g,} xs` になる。
  - 受ける側は、record pattern の引数で書く。省略できる引数は default で表す（3b）: `my f {x = 0} y = x + y`。
  - **先頭の省略可能な record 引数は C 風の呼び出しで省ける**（確定, 2026-12-12, ユーザーの決定）。関数の先頭の引数が全 field を省略できる record で、名前つき引数がなく、位置引数が 1 つ以上あるとき、最初の位置引数の型で決める。record ならそのまま渡す。record 以外なら先頭に `{}` を 1 つ補う。record かどうかが未知なら判定を保留する。
  - 例えば `my f {x = 0} y = x + y` に対して `f(2)` は `f({}, 2)` と同じになる。`f(r)` の `r` が record なら、明示的に渡した `r` で部分適用する。明示した record の型が合わない場合も、空の record を補って解釈し直すことはない。
  - この補完は ML 風の並置やパイプには適用しない。`f()` と `f(())` は等価であり、どちらも unit 一つを位置引数として同じ補完判定を行う。例えば `my f {x = 0} () = x` なら両方とも `f({}, ())` となる。名前つき引数だけの `f(x = 1)` は引き続き record の部分適用である（確定、2026-12-18 のユーザー決定。2026-12-12 の補完規則における unit の扱いを明確化）。
  - **高階の引数**（確定、2026-12-14、ユーザーの設計判断）。補完は呼び出す関数の型に基づいて決める。`my f g = g(2)` の型は `(int -> ['e] 'a) -> ['e] 'a` となる。`my h {n=4} x = n` に対して `h(2)` は補完できるが、`f h` は型エラーになる。矢印への cast で引数を消さない。`f (h {})` と明示すれば、`f` に渡す前に一度だけ record を適用する。呼び出すたびに適用するなら `f (\x -> h({},x))` と書く。
  - 名前つき引数として読むのは、C 風の引数リストの直下の `名前 = 式` だけ。`&x = v`（state の更新）は今までどおり。ML 風の並置（`f x = 1`）には、この略記は無い。
  - 計算を受け取る可能性がある位置引数は計算のまま渡す。後続の名前つき引数で呼び先を選ぶ場合も、選ばれた関数がその計算を評価する。[章5.5](05-effects.md) 参照（確定, 2026-12-14、ユーザーの決定）。
  - 構文解析器は `f(x = 1, 2)` をすでに読める（引数の中の `AssignmentTail` として。2026-11-26 に確認）。名前つき引数としての解釈は、後段（HIR への変換）で行う。

```yuami
my f {x = 0} y = x + y
f(2)              // f({}, 2)
f(2, x = 1)       // f({x: 1,}, 2)
my g = f(x = 1)   // record だけを渡す
g 2
```

- 空白は意味を持つ（`f(x)` と `f (x)` と `f: x` は別。章1.4）。
- `.` / `::` / `(...)` / `[...]` の後置と ML の並置は、prelude のどの infix 演算子よりも強く結合する。

```yuami
1 + f x          // 1 + (f x)
not x.field      // not (x.field)
```

- 前置演算子（`-` や `not`）は application より弱い（確定, 2026-11-04）。`-f x` は `-(f x)`、`not f x` は `not (f x)`、`-x.abs` は `-(x.abs)`。

- 並置の右辺では、空白の直前で止まる。そのため `f g(x)` は `f (g(x))`、`f g (x)` は `(f g) x`。

- 並置の引数に入るとき、外側の演算子の結合力は引き継がない。引数の終端で
  外側の結合力に戻る。`each 1..20 + each 1..20` の両引数はそれぞれ `1..20` となる。
  〔確定、2026-12-16〕出典はユーザーの設計判断、Y2 固定版
  `a58eefc31:crates/parser/src/expr/tail.rs` の `ExprLedTag::MlNud`。

出典: `main:web/docs/ja/reference/application.md`

## 3.4 lambda　〔仮採用〕

```yuami
\x -> x + 1
\x y -> x + y     // \x -> \y -> x + y
```

- `\pat -> body`。引数は名前に限らず pattern を書ける。複数並べるとカリー化された lambda になる。
- `->` の直後で改行し、深く字下げした場合、その文列を lambda の本体とする。同じ行で始まる本体には従来の式の規則を使う。〔確定、2026-12-14〕 出典: ユーザーの言語設計判断（2026-12-14）。
- label を束縛する仮引数は `\'done -> 'done.return 42` のように書ける。`\('done) -> 'done.return 42` と同じ label を束縛する。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。
- 引数に書ける pattern は irrefutable（必ず成功するもの）だけ（確定, 2026-11-04）。tuple・record・`_`・名前は書けて、`\(just x) -> x` のように失敗しうるものはエラー（`case` を使う）。`my` の分解と同じ規則。

```yuami
\(a, b) -> a + b
\{x, y} -> x + y
\_ -> 0
```

出典: `main:notes/design/yulang-language-report.md` §6.4

## 3.5 block と `with`　〔仮採用〕

```yuami
{
    my x = 1
    x + 1
}

target with:
    our helper = ...
```

- block は文を順に評価し、最後の式が値になる。
- **式は、書いた順（左から右、上から下）に評価される**（確定, 2026-11-06）。tuple の成分、関数の引数、record の field（と spread）、`let` の右辺→本体のどれも同じである。値を使わない式も、評価はされる。
- 式の `with:` は Haskell の `where` に近い（確定, 2026-11-04）。`target with:` の下に書いた binding 群は、`target`（tail）から見える局所の名前になる。式の `with` は companion を足すものではない。

```yuami
my area r = pi * r * r with:
    our pi = 3.14159         // our なので、本体 pi * r * r から見える
    my unused = 1            // my なので、本体からは見えない（with: の中だけ）
```

- `with:` の中で `our` / `pub` を付けた binding は tail から見え、`my` を付けたものは見えない（確定, 2026-11-04）。
  `with:` の中では `our` と `pub` に違いはない（どちらも tail から見えるだけ）。
- `with:` の中の `our` 同士は順番を問わず参照できる（確定, 2026-11-04）。値制限を受けるもの（関数適用を含む式）だけは、値制限を受けるもの同士の上下を入れ替えるとエラーになる。lambda・literal・constructor など値制限を受けないものは、どこに置いてもエラーにならない。

```yuami
my area r = c * r with:
    our c = base * 2          // 関数適用（演算）を含む → 値制限を受ける
    our base = 3              // literal → 値制限を受けない。下にあってもよい
    our d = f 1               // 値制限を受ける
    our f = \x -> x          // lambda → 受けない。下にあってもよい
```

  （上の `c` と `d` を入れ替えるとエラー、`base` と `f` の位置は自由、というのが現時点の読み。D2・D3 との関係は E15 で確かめる。）

出典: `main:notes/design/yulang-language-report.md` §6.5

## 3.6 `if`　〔仮採用〕

```yuami
if n < 0: "negative"
elsif n == 0: "zero"
else: "positive"

if cond { a } else { b }
```

- `if` は式で、条件は `bool`。`elsif` と `else` を持てる。条件は上から順に試す。
- `if`、`elsif`、`else` の `:` に続けて、同じ行に波括弧で始まる式を書ける（確定、2026-12-29 のユーザー決定）。
  通常の式と同じく §3.1 の規則で block と record を読み分ける。
  たとえば `if b: {say 1; 2} else: 0` の最初の腕は block、`if b: {x:1, y:2} else: {x:3, y:4}` の両腕は record である。
- `else` がないとき、式全体は `opt` になる（確定, 2026-11-04。以前の「`()` を返して値は捨てる」を改訂）。then 側の値 `v` は `just v`、通らなかったときは `nil`。結果は使っても使わなくてもよい。
- **後置 `if`**（確定, 2026-11-08, ユーザーの決定。パーサは 2026-11-08 に対応済み。設計は `notes/design/2026-11-08-postfix-if-addendum.md`）。式の後ろに `if 条件` を置く形 `式 if 条件` を許す。`else` は付けられない（`else` が要るときはブロック形を使う）。結果は上の規則どおり `opt`（条件が真なら `just v`、偽なら `nil`）。糖衣であり、`if 条件: 式` の前置の形への書き換えで意味が決まる。
  - **結合力は最も弱い**: `|`（3.9）よりも、インラインの `:` の本体よりも弱く、後置 `if` はその左側の式全体にかかる。たとえば `say: 1 + 2 + 3 if 6 < 7` は `(say: 1 + 2 + 3) if 6 < 7` と読む。もし `:` の本体の中に入ると、`say` の引数が `opt` になり、意味が変わってしまうため。同じ理由で、`for x in xs: last if done` は、ループ全体が `done` で守られる読みになる。各回の中で守りたいときは、ブロック形か括弧を使う。
  - 前置の `if` との区別は、`if` に続く条件を読んだ後に、`:` か `{` が来るか、文の終わりが来るかで決まる。
  - 括弧の中（`(x if c)`）にも、式として置ける。
  - 読む人の驚きの観点（章0の方針）から、条件が行の最後に来る形は、`return x if c`・`last 'outer if done` のような早期脱出のガードで最も自然に読める。`opt` が型に出るので、`a = 1 if false` のような「評価されない束縛」の驚きは、型で追える。

```yuami
if cond: do_something()          // 結果の opt unit を捨てて文として使える
my r = if x > 0: x               // opt int
```

- 文の位置で値を捨てても警告は出さない（確定, 2026-11-04）。

- 条件が effectful な場合の扱い（junction。`all` / `any`）は章5 で書く。

出典: `main:web/docs/ja/reference/control-flow.md`

## 3.7 `case`　〔仮採用〕

```yuami
case n:
    0 -> "zero"
    x if x < 0 -> "negative"
    _ -> "positive"
```

- arm は上から順に試し、最初に pattern が合って guard が真になった arm が選ばれる。
- **case 全体の静的な effect 行は、全 arm の guard と body の行を合流する**（確定, 2026-11-08, ユーザーの決定。保守的な規則）。先行する arm が必ず合うせいで、後ろの arm に実行時には決して到達しなくても、その arm の effect を行に含める。たとえば、先頭が default も guard もない wildcard `_ -> 1` で、第二 arm の guard が `Tick` を起こす関数を呼ぶとき、case 全体の型は `Tick` を起こしうる行を持つ。理由: `if` の両枝の行を合流する規則と揃い、行の計算が網羅性の解析の強さに依存しないため。実際には呼ばれないことは、実行の順序（最初に合う arm だけが選ばれる）から別に言える。
- guard は pattern の後ろに `if` で書く（確定, 2026-11-04。`where` は宣言の型制約に使うので guard には使わない）。guard からは pattern が束縛した名前が見える。
- arm の本体が複数文のときは、`->` の後ろを改行して字下げすれば block になる（章1.3 の規則）。波括弧 `-> { ... }` でも書ける（確定, 2026-11-04）。

```yuami
case n:
    0 -> "zero"
    x ->
        my y = x * 2
        y + 1
```

- **`case:`（対象の式なし）は、一引数の関数を作る**（確定, 2026-11-06）。`case:` は `\x -> case x:` の略で、パイプライン（章3.9）の右辺や、関数として渡す場所に置ける。arm の意味は `case x:` と同じ。

```yuami
my handle = case:
    ok res -> res
    err e  -> fail_page e

route req | http_err::wrap | case:      // パイプラインの最後に置く
    ok res -> res
    err e  -> fail_page e
```

  **`catch:`（対象なし）も、一引数の関数を作る**（確定, 2026-11-07）。`catch:` は `\a -> catch a:` の略で、arm の意味は `catch a:` と同じ。
  **`x | catch:` では、左辺 `x` の effect は handler に届く**（確定, 2026-11-08, ユーザーの決定。E7）。`x | catch: ...` は `catch x: ...` と同じ意味で、左辺は評価されずに**計算のまま** `catch` に渡り、`catch` の中で実行される。パイプラインが左辺を「先に評価する」というのは、計算を引数に渡す順序の話であり、`x` を実行してから渡す意味ではない。これは `|` の一般の規則（3.9）の一例で、`catch` の特別扱いではない（2026-11-08, ユーザーの訂正）。
  `case:` が取る引数はちょうど 1 個。複数の値を受け取るには、一つの tuple を渡して `(x, y) -> ...` の形で分解する。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。

- **網羅性を検査する**。どの arm にも合わない場合があるなら、エラーになる（確定, 2026-11-04）。
- 網羅性の細部（guard 付きの arm の扱いなど）は [章3b](03b-patterns.md) に書く。

出典: `main:web/docs/ja/reference/control-flow.md` §case、`main:notes/design/yulang-language-report.md` §6.7

## 3.8 `catch`（骨格のみ）　〔意味は章5〕

```yuami
catch expr:
    value -> value
    effect_pat, k -> body
```

- arm の pattern が 1 個なら value arm、2 個なら effect arm。effect arm の 2 個目の pattern は継続 `k` を受け取る。
- handler の意味、effect の「引ける」条件（章末 T2）は章5 で書く。

出典: `main:notes/design/yulang-language-report.md` §6.8

## 3.9 パイプライン `|`　〔存在は確定、細部は仮採用〕

```yuami
"data" | parse | render
xs | map f
```

- `x | f` は左辺を右辺に渡す。**あらゆる計算が `|` を通して流せる**（確定, 2026-11-08, ユーザーの訂正）。左辺は値としてでなく**計算**として右辺へ渡る。`catch` だけの特別な規則ではなく、`x | catch: ...` が `catch x: ...` と同じ意味になるのは、この一般の規則の一例である。conduit のように、計算どうしを `|` でつなげられる必要があるため。`|` に専用の評価規則はなく、`x | f` は `f x` と同じ意味である（確定, 2026-11-09, ユーザー。引数の行の cast と起動時放出も同じ。5.5c）。計算どうしをつなぐこと（conduit）に専用の意味は無く、普通の effect と handler で書く（確定, 2026-11-09, ユーザー: handler が effect を受けて effect を出せば十分）。残る細部（結合力との整合、評価順と hygiene、計算を受ける引数の型の表し方）は `notes/ideas/2026-11-08-pipe-computations.md`。`lhs | rhs` は `rhs lhs`（確定, 2026-11-04）。左辺は右辺の**最後の引数**になる。`xs | map f` は `map f xs`、`xs | map f | filter g` は `filter g (map f xs)`。
- `|` の結合力は全演算子の中で一番弱い（確定, 2026-11-04）。左辺は `and` / `or` を含む式全体になる。

```yuami
xs | map f == ys           // xs | (map f == ys)
1 + 2 | f                  // f (1 + 2)
a and b | f                // f (a and b)
```

出典: `main:web/docs/ja/reference/idioms.md`、`main:notes/design/yulang-language-report.md` §6.3

## 3.10 parser DSL（`rule { ... }` と `~"..."`）　〔仕様に入れると確定〕

`~"GET :resource"` や `rule { ... }` は parser 値を作る。`case` の arm では**入力文字列全体**にマッチし、名前付き capture を binding にする。

```yuami
my request(source: str): str = case source:
    ~"GET :resource" -> resource
    _ -> "no match"
```

- 意味が大きいので、専用の章（parser DSL）を後で立てる。ここでは、`case` の arm に parser pattern が書けることだけを述べる。

出典: `main:web/docs/ja/reference/parser-dsl.md`

## 確認してほしい点

- **E6** `|` の結合力が実装で一番弱くなっているか確かめる（仕様は確定）。
- **E7**（解決, 2026-11-08）: `x | catch:` で、左辺 `x` の effect は handler に届く。左辺は計算のまま渡る（上の `catch:` の項）。
