# 操作のスカラー payload に書いた型注釈

操作が受け取る型と、handler の腕で名前に束縛する型は区別する。
[§3b.7](../../../spec/03b-patterns.md#3b7-pattern-の型注釈) の型注釈と
[§5.2](../../../spec/05-effects.md#52-catchhandler) の照合規則に従う。

```yuami
act ask:
    our get: int -> int
pub f() = catch ask::get 41:
    ask::get (n:float),k -> {say n; k 1}
say f()
```

`n` は、宣言された整数 payload を浮動小数点数に変換した値である。
`n` の表示は `41.0` で、継続に渡す整数は `1` のままである。
型注釈は反駁可能な型テストではない。
`n:bool` の場合は操作の宣言と一致しないので、未使用の関数の本体、
guard が偽の腕、前に全域的な腕がある場合でも検査時に診断する。
普通の整数 binder に `n as float` を適用する例と比較して、公開型、
評価結果、guard の順序、残る効果が一致することを確認する。

## 対象と核での扱い

型引数のない操作の宣言が既に一つのスカラー型を指定した場合に限り、
腕全体の単純な型注釈付き binder を扱う。既存の普通の scalar case の
注釈の解析と表示変換を使い、元の payload と reply の制約を変えない。
推論では宣言済みの値のポートから注釈の型のポートへの制約を生成する。
名前だけが後者を指す。実行でも元の packet の値を一度取り出し、腕の
変換された値に名前を束縛する。失敗しない照合として扱い、guard と
継続の処理、shallow handler の残余は既存の規則に従う。

[OperationPackets.Fits](../../../lean/Yulang/OperationPackets.lean) は解決済みの
操作の宣言と受け渡す値の形の整合を扱う。
[PureCasts.mapValue_allRequests](../../../lean/Yulang/PureCasts.lean) と
`bind_pure_map` は値だけを変換する処理が要求を保存することを示す。上の処理はこれらを組み合わせた核の範囲で、
宣言の payload の型を変えたり、送信の行や再開時の reply を変更したりしない。
Rust のソースからその合成への一般の対応は未証明である。
操作局所の型・行の変数、親の型引数、複数の成分を持つ packet の
注釈はこの実装で増やさない。通常の数値の部分型関係で合わず、書いた場所に
ユーザー定義の変換経路が見える場合には、固定型の不一致とは診断せず、従来の
処理に委ねる。その変換を操作の腕で実行できる範囲はここでは広げない。

## 確認方法

```sh
cargo test -p yu-core --features syntax,cps-experiment --test scalar_operation_annotations
cargo test -p yu-core --features syntax --lib operation_annotation_does_not_claim_other_pattern_shapes_or_cast_routes
node notes/verification/scalar-operation-annotations/check-playground.mjs .
```

正常例には同じ型の束縛、数値の拡大、guard の失敗、継続を再開しない腕、
計算引数を受け取る handler、括弧、型別名、再開後の要求が外側の handler に届く場合を含む。
負例では全ての CLI の検査・実行経路、Playground の診断が同じ
注釈を拒否することを調べる。日本語と絵文字の後のバイト範囲と、
編集中に注釈の型を変更した後の再実行も検査する。
単体検査は既知の nominal 型、`any`、積、関数型、list、wildcard と
字句スコープにあるユーザー定義の変換が、この限定した scalar binder の
検査の対象外であることを確認する。対象外のソースが実行できるという主張ではない。
