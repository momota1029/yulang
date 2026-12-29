# はじめに

Yuami は、制御の仕組みをライブラリとして書ける関数型言語です。
早期 return、非決定的な探索、可変な束縛、エラーの送出は、どれも algebraic effect という一つの仕組みの上に乗っています。
型は推論されるので、注釈はほとんど要りません。

::: warning プレビュー版
これは Yuami 0.2.0 のプレビュー版です。処理系は作り直しの途中で、言語の一部はまだ動きません。
このガイドに載せた例は、すべて今の処理系で実行して出力を確かめたものです。
:::

```yuami
say: if all [1, 2, 3] < any [4, 5, 6]:
    "found a pair"
else:
    "nothing"
```

```text
found a pair
```

この `if` は、左の list の要素一つ一つを、右の list の要素全部と比べています。
ループも補助関数もありません。`all` と `any` はただの値で、比較演算子のほうがそれらを持ち上げます。

同じ仕組みで、非決定的な探索も書けます。

```yuami
say: {
    my a = each 1..
    my b = each a<..
    my c = each b<..
    guard: a * a + b * b == c * c
    (a, b, c)
} .once
```

```text
just (3, 4, 5)
```

三つの `each` が値を一つずつ選び、`guard` が条件に合わない選び方を捨てます。
`.once` は最初に見つかった一件を `opt` で返します。
コードは上から下へまっすぐ書かれていますが、裏では分岐とやり直しが走っています。

## 試し方

いちばん手軽なのは <a href="/" target="_self">Playground</a> です。ブラウザの中で処理系が動きます。

手元で動かすときは、`yuami` コマンドをインストールします。

```sh
curl -fsSL https://yulang.momota.pw/install.sh | sh
```

Windows では PowerShell で次を実行します。

```powershell
irm https://yulang.momota.pw/install.ps1 | iex
```

`~/.yuami/bin` に入り、`PATH` に追加されます。すでに `~/.yulang` がある場合は `~/.yulang/bin` を使います。
ソースからビルドする場合は、リポジトリを取得して
`cargo build --release --locked -p yu-core --features syntax --bin yuami` を実行します（Rust のツールチェーンが必要です）。

`yuami` で、ファイルを実行したり型を調べたりできます。

```sh
yuami run hello.yu            # 実行する
yuami check --types hello.yu  # 型検査をして、公開した束縛の型を表示する
yuami test hello.yu           # テストを実行する
```

## 最初のプログラム

`say` は値を一行で表示します。

```yuami
say "Hello, World"
say: 1 + 2
```

```text
Hello, World
3
```

`say: 1 + 2` の `:` は、右側全体を引数として渡す書き方です。`say (1 + 2)` と同じ意味になります。

## 束縛と公開

`my` で名前を付けます。左辺に引数を並べると関数になります。

```yuami
my double x = x + x
my add x y = x + y
say: double 21
say: add 1 2
```

```text
42
3
```

名前の見える範囲は、束縛の前に置く言葉で決まります。

- `my` — 今いるスコープの中だけで見える
- `our` — 囲んでいるモジュールの中で見える
- `pub` — モジュールの外へ公開する

`pub` にした束縛は、`yuami check --types` が推論した型を表示します。
たとえば `pub double x = x + x` には、次の型が付きます。

```text
double: 'a -> 'a where 'a: Add
```

`'a` は型変数で、`where 'a: Add` は「`'a` は足し算ができる型であること」という条件です。
`double` は整数にも浮動小数にも使えます。

## 次に読むもの

- [値と関数](./values)：データの形、パターン、関数、可変な束縛
- [エフェクト](./effects)：`act` と `catch`、非決定性、エラー
- [role](./roles)：型ごとの振る舞いを宣言して実装する
