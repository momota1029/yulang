# `std::text::str::ref` は文字列参照用メソッドの置き場所

Status: Decided（2026-12-17、持ち主の決定）。[§8.5](../../spec/08-errors-std.md) を参照。

[文字列モジュール](../../lib/std/text/str.yu)の `pub type ref with:` は
`lines` と `replace_once` を定義する場所に限る。`std::text::str::ref` を
型注釈に書ける名前として追加しない。文字列参照の型は `ref 'e str` である。

```yulang
{my $buffer = "start"; my r: ref _ str = &buffer; r.get()}
```

`b8a53bd64` 相当の release CLI で次を照合した。いずれも期待どおりである。
具体的な診断名はこの決定で固定しない。

| 型注釈 | 期待値 | 実測 |
|---|---|---|
| `ref _ str` | `"start"` | `"start"` |
| `std::prelude::ref _ str` | `"start"` | `"start"` |
| `std::control::var::ref _ str` | `"start"` | `"start"` |
| `std::text::str::ref _ str` | 型名として拒否 | `Unsupported(TypeExpression)` |

末尾が `ref` であることだけを根拠に、任意のパスを汎用の参照型へ解決しない。
