# 有限で完全な負証拠: normalized bounds を含む

rank cut は小さい wire に向くが、その表現や符号化は完全性の前提にしない。別モジュールでは有限な directed pair table P、名前集合 U を使う。変数間の normalized constraints/intervals が P に入り、P 内で両端が合う二辺があれば合成も P にある。P の相互辺と、usable な同名式は U の membership を保つ。site は内、usable constructor 行は外。データ検査のみ。

完全性の存在証明は、normalized facts に現れる有限な端点集合の積から実 Bound の部分表を、原 site・表端点・可視 equation 端点を含む有限集合から実 Alias 到達集合を選ぶ。等しい端点の Bound には対を要求しない。出力の外部権威に関する完全性ではない。選んだ表を検査する実行版は古典選択に依存せず、候補可否や起源の決定を追加しない。
