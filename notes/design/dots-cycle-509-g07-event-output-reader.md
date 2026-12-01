# G07: 元の frame から B6 出力を読み直す

元 candidate tape と選択された frame は別に検証すべき入力。残る
一箇所として、その同じ frame の各出力を、宣言にある exact body
lookup、元 atlas の実 occurrence/ordinal、元 slot の代入から読み直す。
出力 binder が不足したらこの構成は失敗するが、言語の拒否とはしない。
与えた原候補の選択や保持 target の意味を出力読取りからは推測しない。
