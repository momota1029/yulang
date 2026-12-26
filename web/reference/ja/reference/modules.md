# モジュールと名前の公開

`mod`で関連する名前をまとめ、`::`でその中の名前を指定する。
同じ名前を繰り返し使うときは`use`で短く書ける。

## `mod`と`::`で名前をまとめる

`mod 名前:`の下に一段深く字下げして宣言を置く。
外から使う名前に`pub`を付けると、`名前::公開名`で参照できる。

```yulang
mod distance:
    my meters_per_km = 1000
    pub meters km = km * meters_per_km

say: distance::meters 3
```

```text
3000
```

親から`distance::meters_per_km`は参照できない。
反対に、子からは親の`my`で定義した名前が見える。

## `my`、`our`、`pub`で公開範囲を選ぶ

同じ入口から`mod`で読み込むコードのまとまりを**`band`**と呼ぶ。
モジュールの直下で定義する名前は、使う場所に合わせて可視性を選ぶ。

| 宣言 | 名前を使える範囲 |
| --- | --- |
| `my` | 宣言したモジュールとその内側 |
| `our` | 同じ`band`の中 |
| `pub` | 同じ`band`の中と外 |

別の`band`から参照するには、途中のモジュールも公開する。
`our`と`pub`は、同じモジュールで同名の[関数や値](./functions.md)を再定義できない。

```yulang
mod price:
    our tax = 10
    pub total amount = amount + tax

say price::tax
say: price::total 100
```

```text
10
110
```

## `use`と`as`で必要な名前を取り込む

`use 経路::名前`は、その場所で名前を直接使えるようにする。
`as`を付けると別名を指定できる。
複数の名前を同じ場所から取り込むときは`{...}`に並べる。

```yulang
use std::int::{add as plus, mul}

say: plus 2 3
say: mul 2 3
say: std::int::add 2 3
```

```text
5
6
5
```

`std::`は標準ライブラリを指す。
通常のスクリプトでは`std::prelude::*`が暗黙に入るため、[`just`や`nil`](./errors.md)には`use`が要らない。

## `*`と`without`で取り込む範囲を変える

`use m::*`は、`m`の中で利用側に公開されている名前をまとめて取り込む。
`without`の後に取り込まない名前を指定できる。

```yulang
mod units:
    pub hour = 60
    pub day = 24

mod shift:
    pub day = 8

use units::* without day
use shift::*
say: hour * day
say: hour * units::day
```

```text
480
1440
```

`without day`を外すと、`day`の参照先が二つになり、使った時点でエラーになる。
その場所で定義した名前は、`*`で取り込む名前より優先される。
`use units::day`のように名前を指定して取り込むと、同名の定義と衝突してエラーになる。
`use units::{*, day as hours_per_day}`では、`day`も`*`の候補に残る。

## `pub use`で名前を再公開する

`use`だけで取り込んだ名前は、そのモジュールの外からたどれない。
同じ`band`の中へ出すには`our use`、外にも出すには`pub use`を使う。
別名で再公開しても、元の宣言の初期化は一度だけ行う。

```yulang
mod tools:
    pub use std::int::mul as product

say: tools::product 6 7
```

```text
42
```

## `mod helper;`で別ファイルを読み込む

`math.yu`に`mod helper;`と書くと、次の4か所が子モジュールの候補になる。
一つだけ存在すれば読み込み、複数あれば曖昧なためエラーになる。

- `helper.yu`
- `helper/mod.yu`
- `math/helper.yu`
- `math/helper/mod.yu`

`mod.yu`に宣言した場合は、そのファイルがあるディレクトリを起点に最初の2か所だけを探す。
`use mod helper::answer`は、`mod helper;`に続けて`use helper::answer`と書く略記である。

別の`band`の公開名を使う場合は、同じ配布単位（`realm`）の中なら`use realm/tools/helper::answer`のように書く。
入口のファイルから上にたどり、最初に`realm.toml`があるディレクトリを起点に`tools/helper.yu`を探す。
`realm.toml`がなければ入口のファイルの親ディレクトリを使う。
