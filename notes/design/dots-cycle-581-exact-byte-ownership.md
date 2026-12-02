# C581: 型の出所と、宣言・式・候補の byte 位置

元 enum 分類は statement ordinal・名前・tag を持つ。SyntaxScope と ExactTape の下で、その ordinal の top row の header は実 enum で、raw bytes は実宣言と完全一致する。予約語 list の方は、この枝の成立する enum 宣言名にできない。

実 call の variant item は UTF-8 byte 長で置かれた独立の span を持つ。元 my 行と角括弧の両方の offset を使い、item span の元 bytes が name::tag にちょうど一致することを示す。実 S2 の readEnumOperand の成功から、同一の name と tag の (a) enum 宣言の top row と (b) call 内 item の bytes の両方を取り出す。byte 数を文字数で代替しない。

任意の元 named impl head では、実 S3 registry ordinal、元 impl の絶対位置、実 S1 の rigidHead リンク、リンク先の元 enum の exact top row と raw bytes が同時に揃う。候補の読み取りの正確さであって、同じ enum の値を受理するか・候補が選ばれるか・where を解いたかは主張しない。従来の arity/shape が等しいだけでは、これら二つの元位置を証拠にできない。
