# roleとメソッド

**role**は、複数の型が共通の名前で提供する操作を定める。
たとえば`say`は、値の型が`Display`を実装していれば、その`.show`で得た文字列を出力する。

## `role`で必要な操作を宣言し、`impl`で実装する

`role Label 'a`の`'a`は実装する型の変数で、`a.label`の`a`はその型の値を指す。
`impl Label bool`では、受け取る値が`bool`のときの動作を定義する。

```yulang
role Label 'a:
    our a.label: str

impl Label bool:
    our b.label = if b: "使用中" else: "空き"

impl Label int:
    our n.label = "%{n}号室"

say: 3.label + " " + false.label
```

```text
3号室 空き
```

呼び出す場所から同じ型に対する実装が複数見えると、どれを使うか決められずエラーになる。
本体を持たないメソッドの宣言で戻り側の[エフェクト行](./effects.md)を省くと、その実装は外側にエフェクトを出せない。

## `where`で引数に条件を付ける

`where 'a: Add`は`'a`に`Add`の実装を要求する。
同じ`+`でも、整数なら和を、文字列なら連結した結果を返す。

```yulang
pub double(x: 'a) =
    where 'a: Add
    x + x

say: double 21
say: double "青"
```

```text
42
青青
```

`Add`を実装していない型の値をこの関数に渡すと、呼び出す側で型エラーになる。
推論された条件も[`check --types`](./cli.md)で読める。

## `Display`と`Debug`で文字列に変換する

`Display`の`.show`は利用者に見せる文字列を、`Debug`の`.debug`は値の構造を調べるための文字列を返す。
次の関数は`Display`を実装した値を受け取って、表示用の文字列をかぎ括弧で囲む。

```yulang
use std::core::fmt::Display

pub quote(x: 'a) =
    where 'a: Display
    "「" + x.show + "」"

say: quote 42
say: quote "青"
say: "青".debug
```

```text
「42」
「青」
"青"
```

通常のスクリプトでは`Display`と`Debug`が初めから見えているので、例の先頭の`use`は省略できる。
`str`の`.show`は元の文字列をそのまま返し、`.debug`は二重引用符も付ける。
[文字列への埋め込み](./text.md)にも`Display`を使う。

## `.名前`で項目とメソッドを選ぶ

`x.name`では、受け手`x`の型が持つ項目や`with:`で定義したメソッドを先に探す。
次にroleやエフェクト行のメソッドが候補になる。

```yulang
my title item = item.title
my labels(xs: list 'a) = xs.map (\x -> x.show)

say: title {title: "月報", pages: 8}
say: (labels [1, 2]).join " / "
```

```text
月報
1 / 2
```

`title`は`title`という項目を持つ値を受け取る。
リスト固有のメソッドを呼びたい場合は、`labels`のように受け手の型を書いておく。
参照の中身に対して呼ぶ場合は[`$x`で値を読む](./control.md)。

## `type`で実装ごとに戻り型を決める

**関連型**は、どの実装を使うかに応じて決まる型である。
`type item`で名前を宣言し、`impl`の中の`type item = ...`で型を定める。

```yulang
role Unbox 'a:
    type item
    our a.unpack: item

struct box 't { value: 't }

impl Unbox (box 't):
    type item = 't
    our b.unpack = b.value

say: (box { value: 6 }).unpack * 7
say: (box { value: "朝" }).unpack + "日"
```

```text
42
朝日
```

`box int`からは整数、`box str`からは文字列を取り出せる。
呼び出し側が欲しい戻り型だけで実装を選ぶことはできない。

## `derives`で比較と表示を定義する

`struct`に`derives Eq, Debug`を付けると、各項目を使って比較とデバッグ表示の実装を作る。

```yulang
struct point { x: int, y: int } derives Eq, Debug
my p = point { x: 1, y: 2 }
say: p == point { x: 1, y: 3 }
say p.debug
```

```text
false
point { x: 1, y: 2 }
```

`p.debug`は文字列なので`say`に渡せる。
`say p`と書くには`point`に`Display`の実装が必要になる。

[型とパターンマッチ](./types.md)と[roleとメソッド選択の仕様](https://github.com/momota1029/yulang/blob/main/spec/06-roles.md)も参照できる。
