# G06 の一段の変数フィールド open record を実 state から読める

literal Int を仮定せず、元 head 一引数 `{ label: 'field, ..'tail }`
の両 lexical 捕捉を frame から使う。提示する root/label/field は
本物の元 demand/head と照会する。全 lower/center/upper 位置で
同じ record 形の元 ordinary 行を要求し、root bounds も検査。
元捕捉にすでにある名前だけを読む。この範囲では `DeepHead` と
全 fitting model における三位置の相関を構成できる。

実 where clause が任意個の変数引数であれば既存の C498 読みと
合成し、同じ lexical tail を保持する `G06CorrelatedRead498` を
追加 callback なしに得る。上端だけを読んで済ませない。
異なる role の第2 clause／第2 argument を実例にする。
任意の入れ子／compound where、選出、mask の一般意味、実際の
子発行の完全性や G06Goal 本体はこの範囲の外。
