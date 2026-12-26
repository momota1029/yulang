# 章3b pattern

状態の凡例は [README](README.md)。pattern は、値に名前を束縛するあらゆる場所に現れる。
`case` の arm、`catch` の arm、関数の引数、`my` の分割代入、lambda の引数は、**同じ pattern の文法**を共有する。

## 3b.1 pattern の種類　〔仮採用〕

| pattern | 例 | 合う値 |
| --- | --- | --- |
| wildcard | `_` | 何でも |
| 名前 | `x` | 何でも。`x` に束縛 |
| literal | `42`, `"hi"`, `true`, `()` | 等しい値 |
| 範囲 | `0..10`, `..0`, `1..` | 閉区間 `[0, 10]` に入る値。片側だけの `a..`（a 以上）・`..b`（b 以下）も書ける。負の整数も bound にできる(`-1..5`, `..-1`。`-` は整数に隣接させる。確定, 2026-11-04)。`..` だけは書けない（確定, 2026-11-04。網羅性は Rust の範囲 pattern と同じ規則） |
| tuple | `(a, b)` | tuple |
| record | `{ x, y }`, `{ x: name }`, `{ x = 0 }` | 指定した field を持つ record |
| list | `[]`, `[x, ..rest]`, `[..init, last]` | list |
| polyvariant | `:ready`, `:some value` | 同じ tag と payload。`:ready` は payload が unit の略記で、`:ready ()` と同じ（確定, 2026-11-04） |
| enum variant | `opt::just x`, `nil` | その variant |
| or | `"yes" \| "y"` | どちらかの選択肢 |
| as | `pat as name` | `pat` に合い、値全体も `name` に束縛 |

```yulang
case point:
    (0, 0) -> "origin"
    (x, 0) -> "on x axis"
    (x, y) -> "other"
```

出典: `main:web/docs/ja/reference/patterns.md`

- `":tag"` は文字列全体の等値を調べる literal pattern。parser pattern で capture を書くには `~":tag"` のように `~"` で始める。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。

- **同じ照合の道筋で、同じ名前を二度束縛する pattern は、静的にエラーになる**（確定, 2026-11-06。Rust と同じ）。`(x, x)` や `(x, _) as x` は拒否される。別々の or の枝に同じ名前を書く `(x, 0) | (0, x)` は許される（3b.6）。重複を許して束縛を選ぶ規則も、二回目以降を等値の制約にする規則も、今は採らない。

- **float の literal pattern は `Eq float`（`==`）で比較する**（確定, 2026-11-06）。`case x: 0.0 -> ...` は `x == 0.0` と同じ答えになる。IEEE 754 なので、`0.0` と `-0.0` は等しく、`NaN` は自分自身にも合わない。float の literal pattern は実数全体を覆えないので、網羅性には数えない（Rust と同じ, 3b.4）。

## 3b.2 名前か、variant か　〔罠: T4、対処は確定〕

pattern の位置で、`red` のような**修飾なしの名前は、variant ではなく新しい束縛**になる。variant に合わせたいときは
`color::red` と修飾するか、先に `use color::*` を書く。

```yulang
enum color = red | green | blue

case c:
    red -> "r"      // red は何にでも合う新しい変数。下の arm は到達しない
    green -> "g"
    blue -> "b"
```

- prelude が re-export する `just` / `nil` / `ok` / `err` などは、修飾なしで variant として使える。
- 式の位置の未解決の `red` は name error だが、pattern の位置では束縛になる。この非対称は暗黙の意味変化なので危険。

出典: `main:web/docs/ja/reference/patterns.md` §enum pattern
この罠への対処は **案 B**（確定, 2026-11-04）。通すが、その後ろで到達しなくなった arm に警告を出す。

| 案 | 上の例の扱い |
| --- | --- |
| A 今のまま | 黙って通る。`name blue` も `"r"` を返す |
| **B 到達不能の警告（採用）** | 通る。ただし `green` / `blue` の arm に「到達しない」警告が出る |
| C Rust 流（E0170 相当） | 走査対象の型が `color` と分かっていて、`red` がその variant 名と同じなら**エラー**（採らない） |

## 3b.3 record・list の細部　〔仮採用〕

```yulang
case config:
    { host: h = "localhost", port = 80 } -> h + ":" + port.show
```

- 明示した field は、default がなければ必須。`field: name` で別名に束縛し、`field = value` で default を与える。
  - **「必須」の意味（確定, 2026-11-08, ユーザーの決定）**: その pattern が**成功するために field の存在が要る**、という意味である。入力の型で field が optional（`{port?: int}`）でも、default なしの `{port: p}` は合法で、field が無ければ pattern は合わず（miss）、次の arm へ進む。入力の型の全値に field があることは要求しない。
    （例は、このすぐ下の箇条書きの外に置いた。）関数の引数や `my` のように、外れてはいけない位置（irrefutable）の規則は、これで変わらない。存在時の payload は、optional の payload の型で束縛される。
- default（`port = 80`）は、その field が型の上で省略可能（`port?: int`）なときだけ書ける。必須の field に default を書いたらエラー（欠けることがないため）。
  pattern に default を書くと、推論が自動的にその field を省略可能（`port?: int`）にする（確定, 2026-11-04）。省略可能な field の型表記は章4.3・章7.5 で扱う。
- default は field が欠けているときに評価される。そのため pattern の照合そのものが effect を持ちうる。
- **引数の default と関数の型**（確定、2026-12-14、ユーザーの設計判断）。関数の型を推論するときは、省略可能な field の値と default の値の両方を束縛先へ流し、default の effect をこの record を受け取る段の行に含める。呼び出し側では関数の矢印を具体化する。field を明示しても、関数の実装に立ち戻って default 由来の値型や effect を消さない。例えば `my h {n=ask::get()} x = n` で `get` が `int` を返すとき、`h` の型は `{n?: 'a} -> [ask] any -> ('a | int)` である。`h(2,n=true)` の型は `[ask] (bool | int)` であり、実行時には `get` を呼ばずに `true` を返す。部分適用 `h(n=true)` でもこの段で `[ask]` を数え、得られた関数の適用時には再び数えない。
- **既定値で選べる関数の適用**（確定、2026-12-17、ユーザーの設計判断）。既定値から来る関数は、その場で入力を評価しうるものとして扱う。例えば `my read {run=(two 0)} = run (ask::get())` では、明示した関数と `two 0` の両方が引数を捨てる場合も、`read` の呼び出しの行に `[ask]` が残る。別の段で入力を使う経路もあれば、その段にも効果を伝える。実行時の評価は選ばれた関数に従う。
- **default の式からは、同じ pattern でそれまでに照合して束縛した名前が見える**（確定, 2026-11-06）。照合は field の記述順（左から右）に進み、先に束縛された名前は、後ろの default の式で使える。同名なら、pattern の束縛が外側の名前を隠す。field の記述順が名前解決にも影響するが、未使用の束縛の警告や型エラーで気づける。or pattern の各枝は、それぞれ自分の枝の束縛だけを見る。 **pattern は記述順に照合され、先行する部分が合わなければ、その arm の残りは打ち切られる**（確定, 2026-11-06）。後ろの default の式は評価されず、その effect も起きない。

必須の意味の例（optional な入力に、default なしの field で照合する）:

```yulang
my read_port(config: {port?: int}): int = case config:
    {port: p} -> p          // port が無ければ miss して、次の arm へ
    _ -> 80
```

```yulang
my outer = 10
case { x: 3, }:
    { x: outer, y: result = outer } -> result    // y が無いので、default の outer は x の束縛 3。結果は 3
```

- record の spread `..name` は、**残りではなく入力 record 全体**を束縛する（record の差は型システム上、十分に扱えないため）。
  他の field があってもよいことだけを示すなら `.._` を使う。
- list パターンの `..` に続くパターンは、直後がコンマまたは閉じ括弧 `]` なら省略できる。`[x, ..]` は `[x, .._]` と同じく、先頭の要素だけを束縛する。〔確定、2026-12-15 のユーザー決定〕
- list の spread の個数は後続の検査で 1 つ以下に制限する。パーサーは複数の `..` を受理し、構文木に全て残す。〔確定、2026-12-01〕 出典: ユーザーの言語設計判断（2026-12-01）。 先頭にも末尾にも置ける。`..name` は**残りの要素の list** に束縛される（`[1, 2, 3]` を `[first, ..rest]` に合わせると `rest = [2, 3]`。確定, 2026-11-04）。record の spread とは違う。

出典: `main:web/docs/ja/reference/patterns.md`

## 3b.4 網羅性　〔確定〕

- **レコードの入力型を腕から推論するとき**（確定、2026-12-14、ユーザーの設計判断）。型が未確定の field は、全ての腕がその位置を既定値なしで読むときだけ必須になる。書かない腕が一つでもあれば省略可能になる。`{b:_}` は値を使わなくても `b` を読む。入れ子の field は親からの経路ごとに区別し、親を省いた腕はその子も読まない。型注釈で既に必須・省略可能と決まっている位置にはその指定を使う。
  - 入力型を決めるときは guard 付きの腕も含める。次に guard なしの腕で、その型の全ての値を覆うか調べる。複数の field が同時に欠ける場合も調べる。網羅できないときに、field を追加で必須にして通すことはない。
  - `{x} -> x, {y} -> y` の二腕だけでは、どちらも省略可能なので `{}` が合わない。例えば `{} -> 0` を加えると網羅できる。
  - `{a:true,b:true}`、`{a:true,b:false}`、`{a:false}` の三腕では、`a` は必須、`b` は省略可能になる。`{a:true,}` を覆う腕が足りない。最後の腕を `{a:false,b:_}` に替えると `b` も必須になる。

- `case` は網羅性を検査し、網羅していなければエラーになる（章3.7）。
- **Rust と同じ**にする（確定, 2026-11-04）。特に **guard 付きの arm は網羅に数えない**。

```yulang
case n:
    x if x < 0 -> "negative"
    x if x >= 0 -> "non-negative"    // guard は網羅に数えないので、これだけではエラー
```

- 「何を網羅とみなすか」の細部は Rust の規則に従う。
- **polyvariant の payload が反駁可能でもよい**（確定, 2026-11-06）。同じ tag の複数の arm を合わせて payload 全体を覆えたら、その tag は丸ごと処理済みになる。guard 付きの arm は数えない。残余の型は、部分的な payload に細分化しない（章4.5、決定4）。網羅性の内部の計算と、残余の型は別である。

```yulang
case x:                 // x : :flag bool
    :flag true -> 1
    :flag false -> 0    // 二つで payload の bool 全体を覆う → :flag を処理済み
```

- symbol / polyvariant の pattern を使った `case` は、`_` を書かなくても網羅できる。走査対象の型が、pattern に書いた tag だけの**閉じた型**になるため（確定, 2026-11-04）。

```yulang
my f x = case x:
    :ready -> 1
    :waiting -> 2
// x : :ready | :waiting（閉じた型）。_ は要らない
```

## 3b.5 `my` の分割代入　〔確定〕

```yulang
my (a, b) = (1, 2)
my { x, y } = some_point
my [first, ..rest] = some_list
```

- **反駁可能な pattern はエラーにする**（Rust の `let` と同じ, 確定, 2026-11-04）。素材は「検査されない」と書いていたが、それは実装の穴として扱う。

```yulang
my (a, b) = (1, 2)       // 反駁不能: OK
my (just x) = some_opt   // 反駁可能: エラー
```

構成子と同じ名前でも、`my just x = some_opt` と `my just(x) = x + 1` は
どちらも関数の定義である。適用の形をしたパターンで分割代入を表すときは
この例のようにパターン全体を括弧で囲む。〔確定、2026-12-26 のユーザー決定〕

出典: `main:web/docs/ja/reference/patterns.md` §my の pattern

## 3b.6 or pattern と束縛　〔確定〕

- **or pattern は左の選択肢から照合し、最初に合った枝で確定する**（確定, 2026-11-06）。その枝の束縛で guard に一度だけ入り、guard が偽なら、右の選択肢を試し直さずに**次の arm** へ進む。`case` と `catch` では guard の内部で `junction` の継続を複数回再開できる（[§5.9](05-effects.md#L356)、2026-12-15 のユーザー決定）。

```yulang
case (1, 2):
    (x, _) | (_, x) if x == 2 -> x    // 左の枝が合い x = 1。guard は偽 → 次の arm へ。結果は 0
    _ -> 0
```
- **or pattern の選択肢は、同じ名前の集合を束縛しなければならない**（Rust と同じ, 確定, 2026-11-04）。
  素材の実装は、違う名前を受け入れて実行時エラーになるが、それは実装の穴として扱う。

```yulang
x | y -> ...          // エラー: 選択肢で束縛する名前が違う
(a, 0) | (0, a) -> a  // OK: どちらも a を束縛する
```

構成子の引数に現れる or pattern も、同じ束縛と guard の規則に従う。
次の例では最初の腕の二つの選択肢がともに失敗した場合と、外側の構成子が
異なった場合に、最後の腕へ進む。〔確定、2026-12-26 のユーザー決定〕

```yulang
my f x = case x:
    opt::just ((y, 0) | (0, y)) -> y
    _ -> 9
say (f(opt::just (0, 5)), f(opt::just (4, 0)), f(opt::just (3, 2)), f opt::nil)
```

## 3b.6' `as` と or の結合力　〔確定〕

- `as` は or（`|`）より弱い（確定, 2026-11-04）。`x | y as z` は `(x | y) as z` で、選択肢の全体に名前を付ける。

## 3b.7 pattern の型注釈　〔確定〕

- **pattern の型注釈は、値の型を制約する**（確定, 2026-11-04）。素材の実装は注釈を無視するが、それは実装の穴として扱う。

```yulang
case 41:
    text: str -> "..."     // 型エラー: 41 は int
    _ -> "fallback"
```

出典: `main:web/docs/ja/reference/patterns.md` §型 pattern は利用できない

## 確認してほしい点

なし（P1〜P5 は反映済み）。
