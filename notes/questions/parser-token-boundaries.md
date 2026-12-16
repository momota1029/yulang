# parser の文字列 token は書記素の途中で終われるか

Status: Open。規則は未決で、このノートは挙動を変更しない。

[parser pattern と prefix 実行](../../spec/09-parser-dsl.md) は、文字列
リテラルを token とし、文字列用の `parse::item()` を一書記素ずつ進める。
ただし一つの token が書記素の途中で終われるかは明記されていない。

`e\u{301}` は、`e` に結合アクセントを付けた一書記素である。次の例では、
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

## 選択肢

- **保留**。静的な `rule` を prefix 実行に渡す対応は進めず、既存の
  `case` と `token` の挙動は変更しない。
- **書記素の境界にそろえる（推奨）**。どちらの経路でも、token の開始と
  終了はもとの入力の書記素境界に限る。上の二例はともに失敗するが、
  `rule { "e\u{301}" }` は一つの token で一致する。既存の `item()`、
  位置、残りの文字列と同じ区切りを使え、Unicode 正規化は導入しない。
  ただし、今は成功する二分割の `case` を拒否に変える互換性変更になる。
- **Unicode スカラーの境界まで許す**。最初の二 token は成功したままとし、
  prefix の `token "e"` も成功させる。このとき残りは結合アクセントで
  始まり得る。分割後の `item()`、列番号、`snapshot`／`restore` の意味も
  合わせて決める必要がある。
