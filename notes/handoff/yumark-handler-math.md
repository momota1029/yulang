# dot 向けの再現例 — handler 引数の数式埋め込み

2026-12-17、`97842964b` の Y3 CLI で確認。組版用の Rust 例、フォント、外部モジュールは不要。
以前の「handler が構造体を返せない」という説明は広すぎた。
[PDF 見本](../verification/yumark-math-pdf.yu)の `with_font (ratio()) 0` は
独自の `box` を返して動く。以下は `build` 内で操作を投げなくても失敗する。

```yu
act a:
    our get: () -> int
my h (e:[a] _) n = catch e:
    a::get(), k -> h (k n) n
    x -> x
my build () = {
    my x = '$x$
    '$\x;$
}
my result = h (build()) 1
say result.mathml
```

- `yulang run file.yu` で最後の `1` が `Unsupported(MlArgument)`。
  `h(build(),1)` では `Unsupported(CallTail)`。引数の書き方を変えても残る。
- `my result = build()` なら `<mrow><mrow><mi>x</mi></mrow></mrow>`。
  `h` は要求のない通常値をそのまま返すので、ここが照合対象。
- handler を残し、`build` の末尾だけを `'$x$` にすると通る。
  先頭に `my n = a::get()` を足しても、埋め込みの有無で同じ差が出る。
- 別の経路で、`struct face {axis:int, name:str}` を宣言して
  `act font:` の中に `our current: () -> face` と書くと
  `Unsupported(TypeExpression)`。こちらは操作の戻り型を読み込む段階から切り分ける。

調査の入口は `script/render.rs` の `formula` と
`script/rows/source/quote.rs` の `formula`。埋め込みの変数参照を通常の式として
解決する経路と、計算引数の経路を比較する。原因の断定や既存テストの変更はしていない。
