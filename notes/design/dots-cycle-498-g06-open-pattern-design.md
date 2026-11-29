# 実 open binder の有限な構文反映

G06Goal の `OpenBinder498` を任意の有限 head pattern で
構造帰納して判定する。app の任意引数、variant、 join、 record
field と残りの spine を別 case にする。`normalize` のあとの
head に適用し、同じ binder が元 where argument に現れるかも
確認する。単なる payload の変数や隠れた field は open tail とは
数えない。これは構文が読めたという判定であり、型付き実訪問、
placement の権限、where の発行、完了とは区別する。
