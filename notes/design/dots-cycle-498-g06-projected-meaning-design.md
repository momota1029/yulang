# G06Goal の独立な二つの部品

元状態・実 where 引数を固定し、物理表が独立の provenance と
一致するなら、旧 executable の可視 constructor 判定を、その
独立 provenance に対する下端 Knows に反映する。source と release
の表現は同じ使用可能式を持つ場合に限って交換できる。未完の等式が
根 raw K2 に効くことを、この可視射影で消さない。

また元 clause と source frame の全引数の WhereArg を保持して
いれば、同じ適合モデルで全引数の WhereMeaning を得る。陽性不一致
は独立の typed positive input が指す候補自身についてのみ反映する。
これは Goal の局所証拠の意味の部品であり、一般の相関証拠の
checker・producer の存在や G06Goal 本体は主張しない。
