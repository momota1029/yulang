# `std::text::str::ref` は型注釈に書く名前か

`lib/std/text/str.yu` は型引数のない `pub type ref with:` に、文字列参照の
`lines` と `replace_once` を載せている。一方、Prelude の参照型は
`ref 'e 'a` で、型注釈では効果行と参照先の型を受け取る。仕様 §8.5 は
`std::control::var::ref` と Prelude の参照型の同一性を明記しているが、
文字列モジュールの `ref` はその記述に含まれない。

```yulang
{my $buffer = "start"; my r: std::text::str::ref _ str = &buffer; r.get()}
```

この式は型注釈で `Unsupported(TypeExpression)` になる。同じ注釈を
`ref _ str`、`std::prelude::ref _ str`、`std::control::var::ref _ str` の
いずれかで書くと、`"start"` が返る。

- **型名の追加は保留し、注釈には既存の参照型を使う。** 文字列用メソッドの
  置き場所と、利用者が注釈に書く型名を別に扱う。新しい型の意味は決めず、
  `ref _ str` で既存の文字列参照を使える。
- **同じ汎用参照型の別名にする。** `std::text::str::ref 'e 'a` も同じ型を
  表し、文字列用メソッドだけが `'a = str` を要求する。解決、表示、効果行を
  既存の参照型とそろえる。
- **文字列に特化した型名にする。** 参照先を `str` に固定するなら、注釈が
  効果行だけを取るのか、効果行も固定するのかを定める必要がある。

推奨は保留。既存の `ref _ str` で同じ操作が書ける。モジュール名で修飾した
注釈を公開仕様にするときは、汎用の別名か、文字列に固定した型名かを先に決める。
