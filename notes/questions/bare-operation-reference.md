# unit を受ける operation の名前を式として使うとき

Status: Decided（2026-12-17、持ち主の決定）。[§3.3](../../spec/03-expressions.md) と
[§5.1](../../spec/05-effects.md) を適用する。以下の期待値には実装前のものを含む。

```yulang
act ask:
    our get: () -> int
our c = ask::get
our app f = f ask::get
```

`()` は unit 一引数である。operation の親の行は、宣言の戻りをたどった最後の
`->` の直後に補う。`ask::get` は `() -> [ask] int` の関数値であり、
これを取得、束縛、受け渡しするだけでは `ask` の要求は生じない。
`ask::get()` で unit を与えると要求が生じる。

| 式 | 期待する型・挙動 |
|---|---|
| `our c = ask::get` | `c: () -> [ask] int` |
| `our app f = f ask::get` | `app: ((() -> [ask] int) -> ['e] 'a) -> ['e] 'a` |
| `our app f = f (ask::get())` | `app: (int -> ['e] 'a) -> ['e, ask] 'a` |
| `my ignore f = 7` の後の `ignore ask::get` | handler なしで `7` |

表の `f ask::get` の結果行にある `'e` には、`f` が実際に受け取った関数を呼び出すことで
生じる要求が含まれ得る。`app` が無条件に `ask` を加えることはない。

## 捕捉の検査

式の位置の `ask::get` は `\() -> ask::get()` とラベルと保護が同じになる。
操作名の受け渡しで境界を一つ余計に作ったり、既存の保護を外したりしない。

```yulang
act ask:
    our get: () -> int
my inner f = catch f(): ask::get(), k -> k 1
catch inner ask::get: ask::get(), k -> k 2
```

- このままなら外側が捕捉して `2` になる。
- `inner` の引数を `(f: () -> [ask] int)` にすると内側が捕捉して `1` になる。
- どちらも最終行の `inner ask::get` を `inner (\() -> ask::get())` に置き換えて結果を比較する。
  `catch` の腕の操作パターンは書き換えない。

## 決定時の差

`b8a53bd64` 相当の release CLI では定義を個別に検査すると、`c` は `Arity`、
`app` は明示的に呼び出した行と同じ型になる。捕捉の二例でも、操作名のままでは
`int` と関数の不一致となり、明示したラムダなら順に `2`、`1` を返す。
修正の対象は式で参照した操作名の型推論と実行である。
