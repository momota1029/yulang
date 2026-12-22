# 空リストを初期値にした fold と疎行列の検査

## 畳み込みの初期値

[§4b.1](../../spec/04b-arrays.md) の裸の `[]` と要素型の不変性、[§4.7](../../spec/04-types.md)
の一般化の範囲を保つ。[§3c.1](../../spec/03c-control.md) の走査では、初期値と各段の戻り値が
次の段の引数になる。要素が一つもなくても、初期値を保存する場所の形は必要になる。

[FoldColumns](../../lean/Yulang/FoldColumns.lean) は要素型の解決後の列配置を扱う。
宣言を識別する番号と順序付きのフィールドを持つ積、タプル、任意の深さのリストを組み合わせる。
`pack_nil` で、レイアウトだけから空の列を準備できることを示す。
`pack_append` と `pack_fold` は、列ごとの連結を繰り返した結果と、行を集めてから列に分けた結果を結ぶ。
`fold_encoded` は、コールバックの各段が表現の変換と可換という仮定の下で、
モナド上の畳み込みの前後に変換を移動できるという条件付きの主張である。
[先頭の扱い](../../lean/Yulang/NestedColumns.lean) は `specializeFirst` に従う。
制約グラフから配置を求める Rust 全体や、個々のコールバックの変換との対応は証明に含まない。

Rust では型制約を解いたグラフから、リスト・タプル・名前付き構造体の列配置を取り出す。
リストの要素型が宣言済みの閉じた積なら宣言の識別子を照合する。タプルの幅は
リストが何段あっても値を供給する辺に沿って保持する。
本体の制約が解けても外向きの型スキームに射影できない場合がある。その場合も本体の列配置は
直接の実行に使える。未解決の候補、プレビュー、失敗した型検査からは配置を取り出さない。
部分適用で初期値と関数が別の式に現れるときは、最後の引数の位置と関数の引数の位置を使う。
引数やクロージャから実行時の表現を得る場合も、実際にその値が流れる経路に限る。
空リストに対する添字アクセスで要素を試しに読む処理はない。

未決定のまま残る場合に限り、走査の先頭と残りを分ける。先頭のある分岐で一段進み、
空の分岐では初期値を返す。範囲の両端を評価する回数と、`Fold` が定める訪問順は変えない。
注釈で固定したリストや配列の種類は変更しない。

```yulang
struct obs {id:int,values:list int}
my step acc i = acc+[obs {id:i,values:[i,i+1]}]
my xs = (0..<3).fold [] step
say: xs[2].values
```

結果は `[2, 3]`。従来の [初期値の注釈に関する制約](2026-12-23-bioc-pcatools.md#今回の範囲外)
のうち、この `fold` の例を解消した。別の文から初めて型が定まるトップレベルの可変変数は対象外。

`5f1087b68f` からの作業時点の[回帰テスト](../../crates/yu-core/tests/script_nested_columns.rs) 20 件で、名前付き関数、部分適用、
外側の値やタプルの要素を使う関数、読み戻し、ゼロ回、評価順・回数、誤った宣言の拒否を検査した。
同じ debug ビルドで `script_rows` 848 件、`cli_cps`・`cps_runtime`・`script_resumed_hygiene`
336 件、下記の 14 ターゲット 330 件（上記の 20 件を含む）、`script_stats` の `bioc::` 14 件が通った。
いずれも `cargo test --locked -p yu-core --features syntax` に `--test` を指定して実行した。

`390fee8c78` で追加された `Fold.map` と範囲の処理に合わせ、名前付きの列を `fold` と `map` の間で
渡すテストを追加した。呼び出し回数を複合代入で数える。この時点で 21 件すべてを再実行した。

```text
script_file_chunks union_index script_arrays script_choice script_list_ports script_list_view
script_lists script_patterns script_text script_reference_annotations script_float_rows
script_nested_columns script_handler_state script_handlers
```
