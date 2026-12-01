# C507: 元の where 節の正の証拠を探索する

入力は元の普通状態、固定の frame、節 ordinal が特定した元の
clause、元の capture と placement。証拠は旧 G06WhereWire499 の
ordered track と lower/center/upper の旧構造経路。独立判断は
WhereArg と元の子引数の All₂ であり、候補探索の成功とは別。

全ての元の状態・翻訳済 Expr・固定 capture について、読取り探索は
旧 Read の証拠がある場合に限り成功し、返す物理行と Bound path は
既存 checker に通る。tracks は元の reads を同順で辿り、実
lower→center と center→upper を返す。元の where 引数・節で個別
の正確さを合成する。元の path/site/release 欄をそのまま扱う場合に
のみ、同じ固定 frame 上の mixed head の成功と接続する。
不成功の分類、候補選択、clash、公開された凍結定義は変更しない。
