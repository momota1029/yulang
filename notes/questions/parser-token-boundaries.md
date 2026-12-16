# parser の文字列 token の境界

Status: Decided（2026-12-16）。文字列 token の開始・終了は、もとの入力の書記素境界に限る。このノートは仕様判断を記録するもので、実装が対応済みであることを示さない。

[parser pattern と prefix 実行](../../spec/09-parser-dsl.md) は、文字列
リテラルを token とし、文字列用の `parse::item()` を一書記素ずつ進める。
ただし一つの token が書記素の途中で終われるかは明記されていない。

`e\u{301}` は、`e` に結合アクセントを付けた一書記素である。判断前の実装では、次の例の
最初の `case` は二つの token で全体に一致する。一方、後の `read_prefix`
に通常の `token "e"` を渡すと失敗する。結合アクセントを文字として直接
書けば、Unicode escape の復号を追加する前のコンパイラでも結果は同じだった。

```yulang
use std::text::parse::*

case "e\u{301}":
    rule { "e" "\u{301}" } -> "matched"
    _ -> "no match"

case read_prefix "e\u{301}!" (token "e"):
    result::ok found -> found.rest
    result::err _ -> "no match"
```

前者の `rule` は各 token を文字列の接頭辞として消費する。後者の
`token` は書記素を扱う標準の文字列操作と `parse::advance` を使う。
なお、静的な `rule { "ab" }` の値をそのまま `read_prefix` に渡すと、
現状は型検査で拒否される。同じ静的な `rule` を両方で使えるようにするには、
この境界の意味をそろえる必要がある。

## 決定と期待する挙動

静的な `rule` と標準の `token` の両方で、開始・終了をもとの入力の書記素境界にそろえる。上の二例はともに `"no match"` を返す。結合アクセントまで含めた `rule { "e\u{301}" }` は、一つの token として一致する。

既存の `item()`、位置、残りの文字列と同じ区切りを使う。Unicode 正規化は導入しない。判断前の実装で成功していた二 token の `case` は、この規則の適用後に失敗へ変わる。静的な `rule` を `read_prefix` に渡せるようにするかは、この判断の対象外である。
