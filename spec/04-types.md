# 章4 型

状態の凡例は [README](README.md)。この章は**表面の型**を扱う。型の形、注釈の書き方、`struct` / `enum` / `type`、一般化。
effect 行の意味（T2・T3）は章5、`role` / `impl` / `where` / `cast` は章6、型の表示は章7 に回す。
素材の effect 行は `;` 区切りで書かれていたが、ここでは新表記の `,` に直してある（[T1](traps.md)）。

## 4.1 基本の型　〔仮採用〕

| 型 | 例 | 備考 |
| --- | --- | --- |
| `int` | `0`, `42`, `-7` | 任意精度（章3.1） |
| `rat` | `1 / 2` | 正確な有理数。`frac` は同じ型の別名（確定, 2026-12-13） |
| `float` | `3.14` | IEEE 754 binary64（章3.1） |
| `bool` | `true`, `false` | |
| `str` | `"hello"` | |
| `()` | `()` | 型名 `unit` も同じ空の tuple を表す（`main:crates/poly/src/types.rs`、`main:examples/state_handler_escape_repro.yu`） |
| `never` | | 返らない式の型（確定, 2026-11-04） |
| `any` | | 最大の型（確定, 2026-11-06）。どんな値も受けられるが、受けた値は何にも使えない |
| tuple | `(int, str, bool)` | 位置で持つ product |
| list | `list int`, `list 'a` | |
| record | `{x: int, y: int}` | 名前を持つ product（匿名） |
| 関数 | `int -> int` | `->` は右結合 |

- **数値の部分型関係**（確定, 2026-12-13, ユーザー決定）。基本型に `int <: rat <: float` の順序がある。例えば `int | float` は `float`、`rat & float` は `rat` になる。値の変換は必要な箇所で行う（[章3.1](03-expressions.md)）。
- `never` は全ての型の部分型（bottom 型）で、注釈にも書ける（確定, 2026-11-04）。`if` の片側が `never` なら、全体の型はもう片側の型になる。`return` や `last` のような返らない式の型にも現れる。
- **`any` は全ての型の上位型（top 型）で、注釈にも書ける**（確定, 2026-11-06）。TypeScript の `unknown` と同じで、`any` 型の値は何にも使えない。TypeScript の `any`（型検査を抜ける穴）とは別物なので注意。推論で負の位置に残った未知の型は `any` になる。junction の `all` / `any`（章3c）は値の名前で、型の `any` とは名前空間が別である。

```yuami
my x: int = if cond: 1 else: fail "oops"    // else 側は never なので int と合う
```

- 要素が 1 つの tuple は末尾に `,` を付けて `(1,)` と書く（確定, 2026-11-04）。`(1)` はグループ化された式で値は `1`。`()` は 0 要素の tuple で unit と同じ。型の `(int,)` も同じ形。

- `(int, int) -> int` は 1 つの tuple を受ける関数の型で、カリー化された `int -> int -> int` とは別の型（確定, 2026-11-04）。`\(a, b) -> ...` は前者になる。

- `xs[i]` は `Index` role を通して解決される（章6）。
- `opt 'a`（`nil` / `just`）と `result 'ok 'err`（`ok` / `err`）は標準ライブラリの enum で、prelude が型と variant の両方を再公開する。

出典: `main:web/docs/ja/reference/types.md`

## 4.2 型変数と注釈　〔注釈の位置は確定、他は仮採用〕

型変数は `'a` と書き、注釈の中に直接出す。**型変数を先に宣言する引数リストはない。**

```yuami
my id(x: 'a): 'a = x
```

- 型を丸括弧で囲むと、その中で型適用が新しく始まる。`Wrap (list 'a)` の内側の `list 'a` と、`(ref _ int)` の内側の `ref _ int` は、それぞれ一つの型適用になる。外側の適用の引数でも同じ規則に従う。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。
- `_` は注釈の中で「推論に任せる穴」。型 constructor ではない。
- 注釈の位置は 3 つある。

```yuami
my x: int = 1                  // binding の注釈
my f(x: int): int = x          // 引数と返り値の注釈
([] as list int)               // 式の途中は as
```

- **型注釈は pattern のどこにでも付けられる**（確定, 2026-11-04）。lambda の引数、分割代入の各要素、`case` の arm の pattern も含む（章3b.7）。

```yuami
\(x: int) -> x
my (a: int, b: str) = p
```

- 式の途中の注釈には `as` を使う。`(e : T)` は colon application（`f: x`）と衝突するので使えない。
- 型注釈は**局所的に使い、許す型**であって、effect は注釈を素通りして推論される（[T3](traps.md)）。
- **値の型の注釈は、公開される型を決める**（確定, 2026-11-06）。推論された型が注釈に収まること（推論結果 ≤ 注釈）を検査し、公開型は注釈の型になる。戻り値の注釈で本体より狭くすれば、公開型から情報が減る。引数の注釈も公開される引数の型を決める。effect の行は例外で、注釈は検査だけを行い、行変数を束縛しない（章5.5・5.5b）。

```yuami
my f(): {x: int} = {x: 1, y: 2}     // 本体は {x: int, y: int}。公開型は () -> {x: int}
my g(n: int) = n + 1                // 公開型は int -> int
```


出典: `main:web/docs/ja/reference/types.md` §Type variable、§`as` による inline ascription

### 型構築子を引数に取る型　〔確定、2026-12-24〕

型変数は引数を取る型も指せる。`'f 'a` と `'p 'a 'b` はそれぞれ一引数と
二引数の適用である。名義型と組み込み型は先頭から一部の引数を受け取ってよい。

```yuami
my keep (x:'f 'a): 'f 'a = x
struct wrap 'f 'a { value:'f 'a }
struct pair 'a 'b { left:'a, right:'b }
my one:wrap list int = wrap {value:[1]}
my two:wrap (pair str) int = wrap {value:pair {left:"tag",right:1}}
```

値の型の種を `Type`、効果行の種を `Row` と書く。型適用 `F A` の種が
`K` なら、ある種 `J` について `A` の種は `J`、`F` の種は `J → K` である。
同じ宣言の同じ型変数の種は一つで、有限でなければならない。使わない仮引数の
種は `Type` とする。`list` と `pair str` の種はともに `Type → Type` であり、
値そのものの注釈は `Type` まで適用したものを使う。型別名は全引数を受け取って
から展開する。別名を部分適用する規則は設けない。`_` はその位置を推論する穴である。

型変数が先頭にあるとき、同じ型を指すと分かった適用を必要な個数だけ末尾から
分けて先頭を決める。`'f int` と `pair str int` では `'f` は `pair str` である。
合併の一方や変換候補だけを根拠に決めない。具体化後の引数にはその型の分散を
使う。未解決の制約は種とともに §4.7 に従う。

出典は 2026-12-24 のユーザー決定と[確認した設計](../notes/design/2026-12-24-type-constructors.md)。

## 4.3 record　〔幅の部分型付けは確定、他は仮採用〕

```yuami
{ x: 3, y: 4 }
{ ..base, x: 3 }          // spread
```

- field access は `.field`。
- spread で field が重複したら、**前に書いたほうが勝つ**（確定, 2026-11-04。JS とは逆）。デフォルト値を後ろに置く形で書ける。

```yuami
my base = { x: 1, y: 2 }
{ x: 3, ..base }          // { x: 3, y: 2 }
{ ..base, x: 3 }          // { x: 1, y: 2 }
```
- **record は幅の部分型付けを持つ**（確定, 2026-11-04）。余分な field を持つ record は、少ない field の型として使える。

```yuami
my get_x(r: {x: int}) = r.x
get_x { x: 1, y: 2 }       // OK: y が余分でも渡せる
```

- **record の型は、意味が等しければ同じ型である**（確定, 2026-11-06）。record の tail（残りの field を表す型）も例外ではない。`never` は値を持たないものの印で、union の単位元（空の union）なので、tail に足しても型は変わらない。`{}` と `{} | never` は同じ型であり、tail の書き方の違いで record 型が別物になることはない。したがって `{ x: 1 }` の型は、有限に書ける record 型として一つに決まる。
- **record の「残り」は、要求側が rigid なときに共変である**（確定, 2026-11-06）。record を「先頭の field `l: A` と、残りの field の型 `R`」として見るとき、要求される側（部分型の右辺、反変の位置、関数の引数側）の残り `S` は、field が決まった rigid な spine に限られる。未知の tail の展開（union・`never`・型変数）は、供給する側（左辺、共変の位置）にだけ現れ、要求側には現れない。要求側 `S` が rigid な spine のとき、`R ≤ S` ならば `{ l: A, ..R } ≤ { l: A, ..S }` である。これは幅の部分型（上）を、先頭以外の field にも同じ形で使うことにあたり、一般の `S` に対する新しい規則ではない。
  **受ける側の要求を、残りに回すとき、先頭で書いた field の要求だけを取り除く**（確定, 2026-11-07）。`{ x: 'a, ..'b }` を要求 `P` に渡すとき、`P` が `x` を要求していれば、それは先頭の `x: 'a` で満たされるので、`'b` には回さない。`'b` に要求されるのは、`P` から `x` の要求を取り除いたものである。残りの `x` は隠れて見えないから、`'b` に `x` を要求しない（`{ x: any }` ではなく、`x` 以外の要求だけ）。

| 受ける側の要求 | `'a` への要求 | `'b` への要求 |
| --- | --- | --- |
| `{ x: int }` | `'a ≤ int` | `'b ≤ {}`（どんな record でもよい） |
| `{ y: int }` | なし | `'b ≤ { y: int }`（`y` は隠れていないので、まだ要る） |
| `{ x: int, y: int }` | `'a ≤ int` | `'b ≤ { y: int }` |

  first-field-wins のため、残りの側に同名の field が隠れていることがある。**隠れた field は、型の上でも無かったことになる**（確定, 2026-11-06）。先に書いた field が勝つと、隠れた field は値にも残らない（`{ x: 0, x: "a", y: 1 }` は実行すると `{ x: 0, y: 1 }` になる）ので、型も同じである。`{ x: int, x: str, ..R }` と `{ x: int, ..R }` は同じ型であり、残りが rigid な spine でも、推論された未知の tail（union など）でも変わらない。したがって、この式の型は主型として一つに決まる。
  **隠れる field の式も評価される**（確定, 2026-11-06）。record の構築は、書いた順に各 field の式（と spread の式）を評価してから、同名の field のうち先に書いたものを残す。`{ x: log 1, x: log 2 }` は `log 1`、`log 2` の順に評価され、effect も起こり、結果は `{ x: 1 }` になる。`{ x: 3, ..base }` の `base` も、`x` が隠れても全体が評価される。
- **spread が前にある record の型は、省略可能な field の仕組みで付く**（確定, 2026-11-06）。`{ ..base, x: 3 }` の `x: 3` は「`base` に `x` が無いときの既定値」である。`base` の型が分かっていれば、その field の有無で決まる。分からないときは、`base` に「`x?: 'a`（あれば `'a`）」を要求し、結果の `x` を `'a | int` とする。record pattern の既定値（`{ width = 1 }`、章3b.3）が作る型 `{width?: 'a} -> 'a | int` と同じ道具である。

  ```yuami
  my with_port(config) = { ..config, port: 8080 }
  // {port?: 'a, ..} -> {port: 'a | int, ..}
  ```

- 対して `struct`（4.4）は名前で区別される nominal な型で、部分型付けを持たない。
- **未注釈の項目読み取り**〔確定、2026-12-29 のユーザー決定〕。たとえば
  `my g p = p.x` の本体だけでは受け手の型が分からないとき、`x` を読む
  要求を残し、`g` を使うたびに受け手の型に応じて解決する。同じ `g` に、
  `x` を持つ無名 record と、読み取り箇所で `x` を参照できる `struct` の値を
  別々に渡せる。項目がない場合や非公開の項目は読めない。
  `my h (p:{x:int}) = p.x` のように無名 record の型を指定したときは
  その注釈に従い、同名の項目を持つ `struct` の値を渡せない。
- 型の表示では、省略可能な field は `?` 付きで出る。例: `{width?: 'a} -> 'a | int`。
- record pattern の default（`{ width = 1 }`）が、省略可能な field を生む（章3b.3）。

## 4.4 `struct`　〔`.0` は確定、他は仮採用〕

```yuami
struct point { x: int, y: int }
point { x: 3, y: 4 }

struct user_id(int)             // tuple struct
user_id(7)

struct pair 'a 'b { fst: 'a, snd: 'b }    // 型引数
```

- `struct` は**名前で区別される** record 型。値は `point { x: 3, y: 4 }` と作る。
- `struct` の値を作るときは field を全部書く。足りない field はエラー（確定, 2026-11-04）。足りない分を別の値から取るなら spread を使う（`point { x: 3, ..p }`）。
- field に default を宣言できる（`struct point { x: int, y: int = 4 }`）。この場合 constructor が受ける record は `{ x: int, y?: int }` になり、`y` を省略できる。値からは `y` は常に取り出せる（確定, 2026-11-04）。

- 位置の field（tuple struct）と名前の field（record struct）は混在させない（確定, 2026-11-04）。tuple struct は位置だけ（`.0`）、record struct は名前だけ。
- tuple struct は位置で field を持つ。field が 1 個でも constructor と pattern を持ち、括弧を書いても payload の型には変わらない。
- tuple と tuple struct の中身は **`.0`、`.1` で取り出せる**（確定, 2026-11-04）。pattern での分解もできる。

```yuami
struct user_id(int)
my id = user_id(7)
id.0               // 7
(1, 2).0           // 1
```

- パーサ（yu-syntax）は `.0` を読める（2026-11-04）。
- `with:` で companion module に method を足す。

```yuami
struct point { x: int, y: int } with:
    our p.norm2 = p.x * p.x + p.y * p.y
```

- 構造 projection（確定, 2026-11-04）: `value.(x, y(4))` は `(value.x, value.y(4))` という tuple、`value.{ first: x }` は `{first: value.x}` という record を作る。同じ `value` から複数の field を取り出す略記。

出典: `main:web/docs/ja/reference/structs.md`

## 4.5 `enum`　〔constructor のカリー化は確定、他は仮採用〕

polymorphic variant の型も存在する（確定, 2026-11-04）。綴りは 2 つあり、同じ意味（確定, 2026-11-04）。`:name payload` の pattern（章3b）に対応する型で、閉じた tag の集合を表す。

```yuami
my f(x: :{ready, some int}) = ...         // { } に tag を並べる形
my g(x: :ready | :some int) = ...         // tag ごとに : を付けて | でつなぐ形
```

tag が 1 個なら、波括弧と `|` を省いて `:ready` や `:some int` と書ける。`:ready` と `:{ready}` は同じ型になる。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。 payload がなければ unit。

型注釈の中では、同じ tag を二度書くと二つ目の名前でエラーになる。
この重複の扱いは次に述べる式の分岐からの推論とは別の規則である。
空の `:{}` は、どの tag も受け取らない閉じた型である。
〔確定、2026-12-26 のユーザー決定〕

```yuami
pub pick (x: :{some int, ready}) = x
pub keep (x: :ready | :some int) = x
my f(x: :{ready, some int}) = case x: :ready -> 0, :some n -> n
my g(x: :ready | :some int) = f x
say: g (:some 3)                       // 3
```

```yuami
pub twice(x: :id int | :id str) = x    // エラー: id が重複
```

```yuami
pub keep (x: :{}) = x                  // :{} -> :{}
my bad () = keep :ready                // エラー: 許される tag がない
```

- **variant の「残り」は推論される**（確定, 2026-11-04）。`case` が一部の tag だけを拾い、最後の腕で残りを受けるとき、その腕で束縛した値の型は「拾った tag を除いた残り」になる。表示は effect の行と同じ形で、残りを行変数で書く:

  ```text
  list (:str 'a | 'r) -> (list 'a, list 'r)
  ```

  これを引数 `list (:str str | :num int)` に当てると、`'r` は `:num int` になり、結果の型に「文字は全部処理した、残りは数字だけ」が出る。
  閉じた型を使った例を示す。[§3b.4](03b-patterns.md) の規則により、
  二つの腕で `:flag` の真偽値をすべて処理すると `rest` の型は `:num int` になる。
  どちらかにガードが付けば `:flag bool` も残る。

  ```yuami
  pub convert (x: :{flag bool, num int}) = case x:
      :flag true -> :num 1
      :flag false -> :num 0
      rest -> rest
  my value x = case (convert x): :num n -> n
  say (value (:flag true), value (:flag false), value (:num 7))    // (1, 0, 7)
  ```

- **tag は一意で、payload は tag ごとに合流する**（確定, 2026-11-05）。`if b then :id 1 else :id "a"` の型は `:id (int | str)` で、`:id int | :id str` という別々の alternative は持たない。`case` が `:id x` を拾えば `x: int | str` の全体が取れ、payload の一部だけを処理して残りの payload を `'r` に残すことはできない。残余は tag 単位で求める。ある tag の全体が処理済みかどうかは、[§3b.4](03b-patterns.md) のとおりガードのない腕の payload の被覆を調べる。全部処理して残りが空になることと、網羅性（章3b.4）は同じ条件である。値の variant には effect の stack weight 相当は要らない（tag は handler に捕まえられない）。
- **行変数 `'r` は利用者が注釈に書かない**（確定, 2026-11-04）。注釈に書けるのは閉じた `:str str | :num int` の形だけで、`:str 'a | 'r` は推論された型として hover などに現れる（`'e?` と同じ扱い）。書けるようにするかは、必要が出てから決める。
- 残りが空のときの網羅性との関係、effect の引き算との関係は上のとおり確定した。形式化は `lean/Yulang/Variants.lean`（`traps.md` T-variant）。

```yuami
enum opt 'a = nil | just 'a

enum event:
    moved { x: int, y: int }     // record payload
    named { name: str }
```

- variant は companion module の member（`event::moved`）。修飾なしで使うには `color::red` と書くか、`use color::*` で入れる。prelude が再公開する `just` / `nil` / `ok` / `err` だけが、はじめから修飾なしで使える（確定, 2026-11-04）。
- **複数の payload を持つ variant の constructor は、カリー化された関数**（確定, 2026-11-04）。部分適用ができ、値としても取り出せる。

```yuami
enum tree 'a:
    leaf
    node 'a (tree 'a) (tree 'a)

tree::node : 'a -> tree 'a -> tree 'a -> tree 'a
my f = tree::node 1            // 部分適用。残りの 2 つを取る関数
```
- variant の payload には、位置の型と record の両方が書ける。
- `error` の variant に record payload を書くことは、パーサは受理するが checker が拒否する。
  **許す**（確定, 2026-11-04）。いまの checker の拒否は実装の穴として扱う。例:

```yuami
error path_err:
    not_found { path: str, hint: str }     // 許す。いまの実装は unsupported syntax で拒否する
```

出典: `main:web/docs/ja/reference/structs.md` §Variant の record payload

## 4.6 `type`　〔確定〕

`type` の宣言には 2 つの形がある（確定, 2026-11-04）。

```yuami
type meters = int                        // alias: meters は int の別名
```

```yuami
type list 'a                             // 名前だけの nominal 型
type ref 'e 'a with:                     // companion を伴う nominal 型
    struct self:
        run: ('a -> ['f] 'a) -> ['e, 'f] ()    // 'f は struct の引数に無いので、run の中で ∀'f（下の rank 2 の規則）
```

- `type T = ...` は **alias**（別名）。新しい型は作らない。
- `type T ... with:` + `struct self { ... }` の形は、**nominal な型**と companion module を作る。
  `struct self` が、その型の中身（field）を宣言する。`=` の alias とは別物なので注意。
- 標準ライブラリの `list` / `str` / `ref` も companion module に method を定義している。

注意: 同じ `type` で、`=` があれば alias、`with:` があれば nominal、と綴りで意味が変わる。

- **struct の field の型にだけ現れる型変数は、その field の中で全称量化される**（確定, 2026-11-07, ユーザーの決定。対象は、ユーザーが書く struct すべて）。`struct` の型引数に無い型変数が field の型に出てきたら、その field は多相である（rank 2）。

  例は上の `ref` の `run`: `'f` は struct の引数 `'e 'a` に無いので、`run` の中で `∀'f` になる。

  `ref` の field は `run` **だけ**である（確定、2026-11-07、ユーザーの決定）。`get` は `run` を使う method である。更新関数が最初の値を受け取ったら、`return` で直近の `sub` から抜ける（3c.4）。後続の呼び出しや書き戻しは実行しない。

  利用者も独自の `ref` を作れる。`run` の型は、渡した更新関数を呼ぶことまでは保証しない。`run` が値を一度も渡さずに正常終了したときは、その呼び出しの直後でプログラムを異常終了させる。これは章3.2 の範囲外アクセスと同じく effect 行に現れず、`catch` や `wrap` では回復できない（確定、2026-12-13、ユーザーの決定）。`run` 自体の effect は残る。

  次は [prelude](../lib/std/prelude.yu) の例である。`builtin::abort` はこの実装でメッセージを付けて異常終了する、戻り型 `never` の呼び出しである。

  ```yuami
  pub r.get() = sub::sub:
      r.run \a -> sub::return a
      builtin::abort "ref.get: run returned without calling the callback"
  ```

  旧世代の `update_effect` と補助の `act ref_update` は持ち込まない。

  - **関数 field の署名での戻り行の省略**（確定、2026-12-16、ユーザーの決定）。省略は純粋な行 `[]` とする。`struct poly { call: 'a -> 'a }` の `call` に、呼ぶと `ask` を使う関数は入らない。固定の効果を許すなら `'a -> [ask] 'a`、値ごとに異なる行を保存するなら `struct poly 'e { call: 'a -> ['e] 'a }` と書く。構造体の型引数に無い `'e` は field の中で全称量化されるので、具体的な効果を隠すためには使えない。
  - struct を**作る**ときは、`'f` を rigid（何の型か分からない）として field の本体を検査する。どんな `'f` で使われても動く本体でなければならない。
  - field を**取り出して使う**ときは、使うたびに `'f` を好きな型で具体化できる。
  - field の型は struct の宣言に全部書かれているので、注釈なしの rank 2 の推論は要らない。lambda の引数が多相になる（`\f -> (f 1, f "a")`）わけではなく、それは別の話で、まだ決めていない。
  - **多相 field の別名**（確定、2026-12-15 のユーザー決定）。`my f = p.call` と束縛したときも、field の宣言で全称量化した変数だけを `f` に引き継ぐ。`struct poly { call: 'a -> 'a }` の `p` なら `my a: int = f 1` と `my b: str = f "x"` は両立する。外側の弱い変数は共有し、ここで新たに一般化しない。型の比較（`∀` を持つ field を持つ struct 同士の部分型）、その他の一般化との相互作用、role の解決との相互作用は未決。`notes/ideas/2026-11-07-struct-field-rank2.md`。

## 4.7 一般化と値制限　〔確定〕

`binding` の右辺が**構文上の値**であるときだけ一般化する（確定, 2026-11-04）。関数値には多相の型が付く。**関数値に値引数だけを渡し、残りの引数を待つだけだと分かる部分適用も値に含める**（確定、2026-12-15 のユーザー決定）。`my keep x y = y` の `my p = keep 1` は使用ごとに具体化できる。引数を計算する `keep (0+1)`、既定値を評価する段、全引数を渡した `id id` などの計算結果は共有する。残った型が矢印であるだけでは値にならず、捕捉した変数も一般化し直さない。

```yuami
my id = \x -> x
(id 1, id "text")           // OK: id は多相

my id2 = (\f -> f) (\x -> x)   // 右辺が計算: 一般化しない（単相）
```

- **裸の `[]` は値であり、再帰的に組み立てる `::` の適用は計算である**（確定, 2026-12-13, ユーザーの決定）。`my e = []` は要素の型変数を一般化する。再帰型の構築で `::` を適用するときは、すべての引数が値でも計算として扱う。要素を持つリテラル `my xs = [1]` には並びの種類と要素の弱い型変数が残る（[§4b.1](04b-arrays.md)、§6.5、2026-12-20 のユーザー決定）。`my f x = [1, x]` は関数値なので、変換がなければ `'a -> array ('a | int)` と一般化できる。
- 再帰する関数の binding は、許される強連結成分（SCC）を作る。
- **SCC の中では、型は単相で連立して解く。多相再帰は、全部注釈した binding だけが使える**（確定, 2026-11-05）。SCC の各 binding は、定義が終わるまで型を一つに固定して使い、終わってから一般化する。例外として、**全引数と戻り値の型がすべて書かれた** binding は、その注釈をスキームとして仮定でき、再帰呼び出しのたびに注釈の型変数を別の型で具体化できる。

  ```yuami
  my depth(x: 'a, n: int): int =
      if n == 0: 1
      else: depth((x, x), n - 1) + 1        // 注釈があるので 'a を変えて呼べる
  ```

  - 「全部書かれた」は、型が全部書かれているかだけで決まる。`_` の穴や注釈のない引数があれば、その binding は単相。effect 行は数えない（T3: 注釈の行は検査するだけで、変数を束縛しない）。
  - 注釈の型変数だけが再帰呼び出しで量化される。その関数が推論する effect 行は、再帰の最中は一つの行を共有する。
  - 同じ SCC の他の binding からの呼び出しにも、全部書かれた binding は注釈のスキームが使われる（暫定。相互再帰での扱い）。
- 値の cycle は拒否される。

```yuami
my make x = x
my a = make b
my b = make a              // エラー: 再帰する component の中で computed value を取得している
```

  これは章2の参照順序の規則（評価される位置に現れた関数は呼ばれたとみなす保守的な判定。確定, 2026-11-05）の特別な場合として拒否される。型の SCC とは別に、評価の依存で判定する。

出典: `main:web/docs/ja/reference/types.md` §Value restriction、`main:spec/2026-06-13-computed-fetch-value-restriction.md`

## 4.7b 型の順序と同一視　〔確定, 2026-11-07〕

`|`（union）は、値を作る側（正の位置、共変）にしか現れない。値を受ける側（要求、負の位置）に現れるのは、`&`（intersection）と、field・tag を要求する rigid な形だけである。したがって、union どうしを「代入する」比較は、実際には起こらない。起こる比較は、いつも「作る側 ≤ 要求」である。

作る側の型の順序は、**要求で定義する**。

```text
S ≤ T   :⇔   すべての要求 D について、T ≤ D ならば S ≤ D
```

要求は union を含まない（4.8 で、注釈に書けない形と同じ）。この定義から、構成子の union への分配が、作る側の同一視として出る。

```text
(int, int | str)   =   (int, int) | (int, str)
```

どんな要求 `(a, b)` に対しても、どちらも `int ≤ a`、`int ≤ b`、`str ≤ b` と同じ制約になるからである。関数や effect の行や再帰型にも、同じ定義をそのまま使える。集合論的な部分型を、別に持ち込まない。

- **variant の型の `|` は、型の union とは別物である**（確定, 2026-11-07）。`:str 'a | 'r` は `:{str 'a, ..'r}` の別表記（4.5）で、tag を並べる**行**であり、引数の位置（負）にも現れる。ここまでの「`|` は正の位置にだけ現れ、要求は union を含まない」は、**型の union** についての話で、variant の行の区切りには当てはまらない。行は tag ごとに一意で、payload は tag ごとに合流する（4.5）。
- 旧い構造的な部分型で成り立つ関係は、すべて保たれる（旧い instance は、新しい instance に入る）。
- 新しい instance は、旧い instance と**要求で等しい**（反映は同値を除く）。旧い体系の instance の集合と、完全には一致しない。
- 7.4b の標準形は、この「要求で等しい」を基準にする。同じ構成子の union は、成分ごとにまとめた形で表示する（`(int, int | str)`。展開した `(int, int) | (int, str)` は標準形にしない）。

- **要素数が違う tuple の union からは位置を選択できない**（確定、2026-12-28、ユーザーの決定）。`(int,int) | (int,int,int)` は値として渡せる。`.0` のように全候補にある位置でも、読み取るには tuple の要素数がそろっていなければならない。添字で取り出した後も、`map` の引数として受け取った後も同じである。

## 4.8 書けない型と、表示に出る型　〔仮採用〕

- 推論結果には union / intersection（`'a | int`、`'a & {width?: any}`）が出ることがある。
  これらを**注釈として直接書くことはできない**（確定, 2026-11-04）。注釈に書ける型は、nominal な型・tuple・record・関数・型変数・`:{...}`（4.5）だけ。値を複数の型から選ぶときは `enum` を作る。H7 の `:ready | :some int` の `|` は polymorphic variant の型の綴りで、一般の union 型を書く構文ではない。
- 注釈を足すと、表示型を意図した公開形に絞れる。表示の規則は章7。

## 確認してほしい点

なし（G5' は H7 で解決）。
