# C595 | S1 の固定境界: 関連型構文の元親とバイト

I-115 案2、I-116 の改訂済み命題 `SurfaceNoFalseRejectionA594I116` は変更しない。この周は S1 のみ。書込み場所、名付き出力の後状態、検査器、一般の Rust AST との同値はこの周の主張ではない。案1、K2、Rust 本体、spec は変更しない。

- 元の行の ordinal・全 span・role/impl の区別を別のフィールドにする。同じ `out` や `'r` の綴りだけでは出どころを決めない。
- role の `type out`、impl の `type out = …` とその RHS、where 句、中の丸括弧の呼出し尾部、名前付き引数とその RHS を分ける。where の引数は `TypeCallTail` の直接子、RHS は `TypeNamedArgument` の直接子。正準の空白が TypeExpression 側に入る場合、authored RHS の開始と CST ノードの生範囲を混同しない。
- 参照では各元行を prefix/token/suffix の組へ分解し、元ファイルの readPositions と実 UTF-8 抽出からバイト一致を示す。別経路の証拠は Rust の CST から各ノードの親と範囲を読む。個別の証拠の合否を Lean で決めるが、任意の Rust ファイルの parsing/lowering の完全性は主張しない。
- 条件は具体的な一行とそれに属する一つの部位。表、モデル、選出済み辞書、ソルバの成功は入力にしない。同じトークンの別親への貼り付け、同じ親の別位置、誤った親種別を区別する。前の文に非 ASCII の文字列があってもバイト数で位置を数える。
