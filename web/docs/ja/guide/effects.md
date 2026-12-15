# エフェクト

Yulang の制御の仕組みは、algebraic effect の上に組み立てられています。
`act` で**操作**を宣言し、操作を呼ぶ側はそれを普通の関数のように呼びます。
その操作が何をするかは、外側の `catch` が決めます。

## 操作を宣言して受け取る

```yulang
act console:
    our read: () -> int

our ask() = console::read()

our run_console(action: [console] _) = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

say: run_console:
    ask() + 1
```

```text
43
```

順に見ていきます。

- `act console:` は `console` という名前のエフェクトを宣言し、その中に操作 `read` を置きます。`read` は引数なしで `int` を返す操作です。
- `ask` は `console::read()` を呼ぶだけの関数です。この時点では、`read` が何を返すかは決まっていません。
- `run_console` の `catch action:` は、`action` を評価している途中で起きた操作を受け取ります。
  - `console::read(), k -> ...` の腕は、`read` が呼ばれたときに選ばれます。`k` は**継続**で、「`read` の呼び出しの続き」を表す関数です。`k 42` で、`read` が `42` を返したことにして続きを実行します。
  - 続きの中でまた `read` が呼ばれるかもしれないので、`k 42` の結果をもう一度 `run_console` で包んでいます。
  - `v -> v` の腕は、`action` が操作を起こさずに値を返したときに選ばれます。
- 引数の注釈 `[console] _` は、「`console` の操作を起こすかもしれない計算を受け取る」という意味です。`_` の部分の型は推論に任せています。

## 継続を何回呼ぶか

handler は継続 `k` を好きな回数だけ呼べます。一回も呼ばなければ計算はそこで止まり、二回呼べば同じ地点から二通りの続きを実行します。

次の例では、`coin` が呼ばれるたびに `true` と `false` の両方で続きを実行し、結果を全部集めます。

```yulang
act flip:
    our coin: () -> bool

our all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]

say: all_paths:
    my a = if flip::coin(): 1 else: 0
    my b = if flip::coin(): 10 else: 0
    my c = if flip::coin(): 100 else: 0
    a + b + c
```

```text
[111, 11, 101, 1, 110, 10, 100, 0]
```

三回の `coin` でそれぞれ二通りに分かれるので、8 通りの結果が並びます。

handler は、継続を呼ぶときに自分の状態を引き継ぐこともできます。
次の `listen` は、`out::say` で送られた文字列をためていき、最後に計算の結果と一緒に返します。

```yulang
pub act out:
    pub say: str -> ()

our add_and_say() =
    my a = 1 + 2
    out::say a.show
    my b = a + 3
    out::say b.show
    a + b

our listen(x: [_] _, log: str): (_, str) = catch x:
    out::say o, k -> listen(k (), log + "<" + o + ">")
    v -> (v, log)

my (value, log) = listen add_and_say() ""
say value
say log
```

```text
9
<3><6>
```

## 型に現れるエフェクト

関数がどの操作を起こしうるかは、その型に現れます。
`yulang check --types` で、`pub` にした束縛の型を確かめられます。

```yulang
act console:
    our read: () -> int

pub ask() = console::read()
pub twice() = ask() + ask()

pub run_console(action: [console] _) = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

pub answer = run_console: twice()
say answer
```

```text
84
```

この例の型は次のとおりです。

```text
ask: () -> [console] int
twice: () -> [console] int
run_console: 'a [console, 'r] -> ['r] 'a
answer: int
```

`ask` と `twice` の型にある `[console]` は、呼ぶと `console` の操作が起きうることを表します。
`run_console` の型 `'a [console, 'r] -> ['r] 'a` は、「`console` とそれ以外のエフェクト `'r` を起こしうる計算を受け取り、`'r` だけを残す」と読みます。
`console` は取り除かれるので、`answer` の型には残りません。

`_` の代わりに名前付きの型変数を書くと、受け取る計算の値と返す値が同じ型であることを注釈で示せます。

```yulang
act console:
    our read: () -> int

pub run_console(action: [console] 'a): 'a = catch action:
    console::read(), k -> run_console(k 42)
    v -> v

pub answer = run_console: console::read() + 1
say answer
```

```text
43
```

型は `_` で書いたときと同じ `'a [console, 'r] -> ['r] 'a` になります。

## 非決定性

標準ライブラリには、上の `flip` と同じ考え方で作った非決定性のエフェクトがあります。
`each` は list や範囲から値を一つ選び、`guard` は条件に合わない選び方を捨てます。
`.list` はすべての選び方の結果を集め、`.once` は最初の一件だけを `opt` で返します。

```yulang
say: (each [1, 2, 3] + each [10, 20]).list

say: {
    my x = each 1..
    guard: x * x > 50
    x
} .once
```

```text
[11, 21, 12, 22, 13, 23]
just 8
```

`1..` は終わりのない範囲ですが、`.once` は一件見つかった時点で探索をやめるので、止まります。

## エラー

`error` はエラーの種類を宣言します。エラーもエフェクトとして流れ、`catch` で名前を指定して捕まえます。

```yulang
error fs_err:
    not_found str
    denied str

my read path = if path == "/secret":
    fail (fs_err::denied path)
else:
    if path == "/missing":
        fail (fs_err::not_found path)
    else:
        "contents of " + path

my read_or_label path = catch read path:
    fs_err::not_found p, _ -> "(missing " + p + ")"
    fs_err::denied p, _ -> "(denied " + p + ")"
    v -> v

say: read_or_label "/notes"
say: read_or_label "/missing"
say: read_or_label "/secret"
```

```text
contents of /notes
(missing /missing)
(denied /secret)
```

`fail` はエラーの値を受け取り、エフェクトとして送り出します。
エラーの腕では継続を呼んでいないので、エラーが起きたところで計算は打ち切られます。

`E::wrap` を使うと、エラーのエフェクトを `result` の値に閉じ込められます。

```yulang
error fs_err:
    not_found str

my read path = if path == "/missing": fail (fs_err::not_found path) else: "ok"

my describe path = case (fs_err::wrap: read path):
    result::ok text -> "read: " + text
    result::err e -> "failed: " + e.show

say: describe "/notes"
say: describe "/missing"
```

```text
read: ok
failed: not_found "/missing"
```

## 他の仕組みもエフェクト

[値と関数](./values) で見た `return` や可変な束縛も、同じ仕組みの上にあります。
`sub:` は `return` という操作を受け取る handler で、`my $x` は `var` という操作を受け取る handler を置きます。
自分で書く handler と、標準ライブラリの制御の仕組みに区別はありません。

## 次に読むもの

- [role](./roles)：型ごとの振る舞いを宣言して実装する
