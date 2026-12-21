# 角括弧と直接定義した index の優先順位

状態：確定。角括弧は `Index` の選択を維持する。

[式の仕様 §3.2](../../spec/03-expressions.md) の `p.index k` に似た表記は、
角括弧とドットが常に同じ宣言を選ぶという意味ではない。名義型の `p[k]` は
[型の仕様 §4.1](../../spec/04-types.md) のとおり、受け手とキーに対応する `Index` を選ぶ。
直接宣言した `.index` が見えても、それだけで角括弧は受理されず、
`Index` の本体もその直接メソッドに置き換えない。明示的な `p.index k` は通常の field・method 選択に従う。

```yulang
use std::list::*
struct item {x:int} with:
    impl Index(bool, value = int):
        our t.index _ = t.x
    our t.index (_:bool) = 99
my p = item {x:42}
say: p[true]
say: p.index true
```

この例の出力は順に `42`、`99`。直接メソッドを除けば両方 `42`。
`Index` の実装を除いた名義型では、ドットの呼び出しは動くが角括弧は拒否される。

この決定は、無名レコードの callable な `index` 項目に対する既存の扱い、
非公開メソッドの可視性、受け手と添字を一度だけ評価する規則、添字付き代入を変更しない。
