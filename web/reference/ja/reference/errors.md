# 値の有無とエラー処理

`opt`は値の有無を表し、`result`は失敗の理由も持てる。
失敗した位置で処理を中断し、呼び出し元に判断を任せるには、`error`を宣言して`fail`でエラーを送る。

## `opt`の`just`と`nil`を見分ける

`opt 'a`の値は、型`'a`の値を持つ`just x`か、値がないことを表す`nil`である。
`str`の`to_int`は10進整数を読み取れたときに`just`を返す。
`case`で分ければ、入力が`"0"`のときと、数を読めなかったときとで処理を変えられる。

```yulang
my label(s: str) = case s.to_int:
    just n -> "%{n} 件"
    nil -> "不明"

say: label "0"
say: label "?"
```

```text
0 件
不明
```

[空かもしれないリストから先頭を読む](./collections.md)ときも、同じ形で`nil`を扱える。

## `result`の`ok`と`err`を取り出す

`result int str`なら、成功時の`ok`は整数を、失敗時の`err`は文字列を持つ。
どちらも通常の戻り値なので、`case`で取り出せる。

```yulang
my count(s: str): result int str = case s.to_int:
    just n -> ok n
    nil -> err "整数が必要"

case count "two":
    ok n -> say n
    err why -> say why
```

```text
整数が必要
```

`opt`と`result`の型名と、`just`、`nil`、`ok`、`err`は、標準の設定なら`use`を省略できる。

## `map`、`and_then`、`unwrap_or`で結果をつなぐ

`r.map f`は成功値に`f`を適用し、その結果を`ok`で包む。
`f`自身が`result`を返す場合は、`r.and_then f`でその結果を直接受け取る。
どちらも`r`が`err`なら`f`を呼ばずに失敗を引き継ぐ。

```yulang
my positive n = if n > 0: ok n else: err "正の数が必要"
my twice n = n * 2
my good = ok 3
my bad = ok 0

say: good.map twice
say: good.and_then positive
my checked = bad.and_then positive
say: checked.map twice
say: checked.unwrap_or 1
```

```text
ok 6
ok 3
err "正の数が必要"
1
```

`r.unwrap_or fallback`は、成功時には`ok`の中の値を、失敗時には`fallback`を返す。
失敗の理由を使う場合は`case`で`err`を取り出す。

## `error`と`fail`で中断し、`catch`で回復する

`error`は失敗の種類と、失敗時に渡す値の型を宣言する。
たとえば`my e = input_err::invalid "four"`はエラー値を作って束縛する。
そのエラーを[エフェクト](./effects.md)として送り出すには、`fail e`か`e.throw`と書く。

```yulang
error input_err:
    invalid str

my read_count(s: str) = case s.to_int:
    just n -> n
    nil -> fail input_err::invalid s

my describe s = catch read_count s:
    input_err::invalid raw, _ -> "入力エラー %{raw}"
    n -> "%{n} 件"

say: describe "4"
say: describe "four"
```

```text
4 件
入力エラー four
```

`catch`では処理するエラーの名前を指定する。
`, _`は中断した計算の続きを捨てる。
最後の`n ->`は正常に返った値を受け取る。

## `wrap`でエラーを`result`に変換する

`error`を宣言すると、エラーを`result`に変換する`wrap`も使える。
`input_err::wrap: 式`は、式が正常に返れば`ok`に戻り値を入れ、`input_err`が起きれば`err`にそのエラーを入れる。

```yulang
error input_err:
    negative int

my read_count n = if n < 0: (input_err::negative n).throw else: n

my value n = input_err::wrap: read_count n
say: value 3
say: value(-2)
```

```text
ok 3
err(negative -2)
```

`wrap`が取り出せるのは対象のエラーに限られる。
リストの範囲外アクセスや整数のゼロ除算による異常終了は、`result`に変換できない。

## `from`と`up`でエラーをまとめる

`app_err`に`input from input_err`を宣言すると、`app_err::up`で`input_err`を`app_err`として投げ直せる。
`app_err::input`は元のエラー値を持つため、呼び出し元で原因を取り出せる。

```yulang
error input_err:
    invalid str

error app_err:
    input from input_err

my require_int(s: str) = case s.to_int:
    just n -> n
    nil -> fail input_err::invalid s

my run s = catch (app_err::up: require_int s):
    app_err::input e, _ -> e.show
    n -> "%{n}"

say: run "23"
say: run "bad"
say: app_err::wrap: require_int "bad"
```

```text
23
invalid "bad"
err input(invalid "bad")
```

最後の呼び出しでは`up`を省略できる。
`app_err::wrap`が`from`で結んだ`input_err`も捕らえ、`app_err`に包んで`err`に入れるためである。

[`error`宣言の仕様](https://github.com/momota1029/yulang/blob/main/spec/05-effects.md)も参照できる。
