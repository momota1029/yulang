# 計算で作ったリストの要素に対する文字列添字

2027-01-02。`dc2b08a1c1` の `syntax` ビルドで次の入力を `yuami check --types` と
`yuami run` に渡すと、いずれも `34..48: InconsistentTypes` になった。

```yu
say: ["@a"].filter(\_ -> true).map(\s -> s[1..])
```

## 原因と境界

[§3.2](../../spec/03-expressions.md) と [§6](../../spec/06-roles.md) の添字選択を調べた。
[型グラフ](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/lists.rs)
では `IndexTail` の 42..47 で文字列の読取りと確定した。要求を消費した後、その選択が
[命令を作る側](../../crates/yu-core/src/effect/nominal/syntax/script/lists.rs)に届かなかった。
`filter` の畳込み結果の要素を読む時点では `Data::Inferred(_, None)` だった。
更新できる累積値には、同じ型の要素から作ったリテラルのような確かなタグがない。
そのため標準の文字列用の分岐を通らず、リストの範囲読取りで拒否された。
呼出し元に戻るときに標準ライブラリへの適用位置が診断に使われる。

未確定スカラーを直接 `str` に制約する試作では、要素型の供給がない
`[].filter(\_ -> true).map(\s -> s[1..])` まで通ったため棄却した。
グラフで標準の文字列添字を選んだときだけ、直接の添字と、一般化した関数の辞書の位置に
選択を残す。後者は同じ関数を文字列とリストの両方で使う場合に必要となる。
整数キーと範囲キーを扱い、読取りで文字列の型制約も検査する。
明示した添字の実装、リストの要素タグの決定規則は変えていない。
追加の記録は確定した添字ごとに既存の表を参照し、対応する位置があれば保存する。
グラフの走査は増やさない。性能差は未計測。

[核の範囲読取り](../../lean/Yulang/ListSlice.lean) は型の選択後、書記素に分けた入力を扱う。
今回の変更は選択を使用箇所へ伝える処理に限る。辞書の選択と Rust への対応は
`ListSlice.text_tail` の主張には含まれない。新しい言語規則や核の演算は追加していない。

## 確認

```bash
cargo build --locked -p yu-core --features syntax --bin yuami
cargo test --locked -p yu-core --features syntax --test cps_runtime --test script_rows -- \
  string_indices_ string_range_reads_ list_range_reads_ index:: \
  scalar_keyed_members_are_captured_before_the_key_and_its_effects --test-threads=2
(cd lean && lean --trust=0 -DwarningAsError=true Yulang/ListSlice.lean)
```

デバッグ情報を省いた開発ビルドで CPS 関係 8 件、推論関係 12 件が成功。
上の最小例は `[a]`、[作例](../../examples/web-recipes/strings/mentions.yu) は
`(s: str)` を `s` に替えた状態で修正前の `165..179: InconsistentTypes` が解消し、
`yuki,hana` を出力した。文字列と整数の混在、整数への添字、上記の未確定の空リストは拒否された。
整数添字で得た文字は `.to_string` を介して表示を確認した。
文字のリストをそのまま `say` に渡す場合は、受け手に `str` を明記した場合も
`Unsupported(FieldTail)` が残る。この表示処理は変更していない。
