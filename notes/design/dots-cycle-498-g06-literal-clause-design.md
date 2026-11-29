# G06 元の where clause の実変数引数を全て replay

同じ authored frame と元 clause を固定し、`frameWhereKids400` の
元 index から実 child の occurrence と demand を反映する。
where 引数の全列が literal 変数なら、各正確な source capture の
下・中・上の有効 bounds を executable に検査。その列から
`All₂ WhereArg` を構成する。任意個の引数、任意の clause position、
元 role を許す。個々の捕捉を point に縮めず、別の引数に置換しない。
compound where は未扱い、`DeepHead` や実際の選出／発行は外。

逆向きも確認する。実変数の WhereArg は、その変数の Tracks から
同じ元 capture の bounds を必要とする。全引数が literal 変数で
ある範囲では全 clause の Bool は相関した読みと同値。
