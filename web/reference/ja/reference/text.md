# 文字列とテキスト処理

`str`は文字列を表す。
0.2.0-previewでは、文字列の分割や変換のほか、パターンによる照合、正規表現での検索、JSONの読み書きができる。

## `%{式}`で値を埋め込む

二重引用符で囲んだ文字列では、`%{式}`の位置に式の値を埋め込める。
文字列への変換には[role](./roles.md)の`Display`を使う。
整数を16進数で表すには、`%`の直後に`x`か`X`を置く。

```yulang
my count = 15
say "合計 %{count + 1} 件"
say "16進表記 %x{count} %X{count}"
```

```text
合計 16 件
16進表記 f F
```

## `len`と`to_bytes`で文字数とバイト数を調べる

文字列の`len`は**書記素**（結合文字を含めて1文字と数える単位）の数を返す。
`std::text::str::to_bytes`でUTF-8に変換した後の`len`はバイト数を返す。

```yulang
my text = "e\u{301}猫"
my bytes = std::text::str::to_bytes text
say text.len
say bytes.len
say: std::text::str::index_range text: 1..<2
```

```text
2
6
猫
```

`e`と`\u{301}`は合わせて1書記素になる。
`index_range`の範囲も書記素を単位とする。
先頭を0として、[`1..<2`](./collections.md)で2文字目だけを取り出す。
文字列の範囲を越えると異常終了する。

## `split`で分割し、`join`でつなぐ

`s.split sep`は区切り文字列`sep`の位置で分割し、`list str`を返す。
`parts.join sep`は隣り合う要素の間に`sep`を入れて、一つの文字列を作る。

```yulang
my parts = "red, green, blue".split ","
my colors = parts.map: \s -> s.trim
say: colors.join "/"
say: "a=b=c".split_once "="
say: "abc".split_once "="
```

```text
red/green/blue
just ("a", "b=c")
nil
```

`trim`は前後の空白を取り除く。
例では[`map`](./collections.md)で各要素に`trim`を適用してから連結した。
最初の区切りだけを使う`split_once`は、区切りの前後の組を[`opt`](./errors.md)で返す。

改行で分けて処理するには`lines`を使う。
改行文字（LF）は直前の行に含める。
文字列全体が改行で終わるときは、その後ろに空の行が1行残る。

```yulang
my raw = "left\nright\n"
say: raw.lines.fold []: \out line -> out + [line.len]
say: raw.lines.index(1).trim
```

```text
[5, 6, 0]
right
```

## `~"..."`と`rule`で文字列全体を照合する

`case`の中で`~"GET :key"`と書くと、`GET`と半角空白1個に続く単語を`key`に束縛する。
`:key`が読むのは英数字か`_`の連続で、入力が残れば次の分岐を試す。
空白を含む残りの文字列を読むには、パターンの末尾で`..`を使う。

```yulang
my command s = case s:
    ~"GET :key" -> key
    rule { "SET " key = word "=" value = .. } -> key + ": " + value
    _ -> "unknown"

say: command "GET name"
say: command "GET name extra"
say: command "SET name=red fox"
```

```text
name
unknown
name: red fox
```

`rule`では、照合する文字列と、取り出す値に付ける名前を分けて書ける。
ここで`key = word`は短い形の`:key`に当たる。
[パーサーの反復と前方一致](./parsers.md)では、何文字まで読み進めるかを指定できる。

## `std::text::regex`で部分文字列を検索する

`find pattern text`は左から最初の一致を返す。
一致の有無は`opt`、正規表現が有効かどうかは[`result`](./errors.md)で区別する。
`find_all`は重ならない一致を出現順に集める。

```yulang
use std::text::regex::*

say: find "[0-9]+" "a12b3"
say: find "[0-9]+" "abc"
say: find_all "[0-9]+" "a12b3"
case find "(" "abc":
    err _ -> say "invalid pattern"
    ok _ -> say "valid pattern"
```

```text
ok(just "12")
ok nil
ok ["12", "3"]
invalid pattern
```

不一致なら`ok nil`、不正な正規表現なら`err`に理由が入る。
正規表現は書記素の途中にも一致することがある。

一致の一部を取り出すには`captures`を使う。
結果の先頭は最初の一致全体で、後ろに括弧で囲んだ部分が番号順に並ぶ。

```yulang
use std::text::regex::captures

say: captures "([a-z]+)([0-9]+)?" "abc"
say: captures "([a-z]+)([0-9]*)" "abc"
```

```text
ok [just "abc", just "abc", nil]
ok [just "abc", just "abc", just ""]
```

最初の式では数字の部分を省略したので`nil`、次の式では0文字の数字に一致したので`just ""`になる。
一致が一つもなければ`ok []`になる。

## `std::data::json`でJSONを読み書きする

`parse`は入力全体を一つのJSON値として読み、`result value str`を返す。
`stringify`はJSON値を書き出し、`result str str`を返す。
どちらも失敗した場合は`err`に理由が入る。

```yulang
use std::data::json::*

my decoded = parse "[1.00, -0, true]"
case decoded.and_then stringify:
    ok text -> say text
    err why -> say why
```

```text
[1.00,-0,true]
```

例の[`and_then`](./errors.md)は、読み取りに成功したときだけ`stringify`を呼ぶ。
数は元の表記を保ち、区切りの空白は変わることがある。
オブジェクトは名前と値の組を出現順に保ち、同じ名前が複数回あっても残す。

[文字列のパターン](https://github.com/momota1029/yulang/blob/main/spec/09-parser-dsl.md)と[JSONと正規表現の仕様](https://github.com/momota1029/yulang/blob/main/spec/08-errors-std.md)も参照できる。
