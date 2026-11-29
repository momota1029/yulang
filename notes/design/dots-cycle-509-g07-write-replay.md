# G07: 保持行の有限照合

C509 の post-write なら、各 event の元の出力をそのまま保持する。
保持済みの state を照合する場合には、依存型を含む Lean の frame 全体
の構文比較ではなく、旧 Check408 の完全な write データを比較する。
write は occurrence/宣言/出力 ordinal/指定 target/元 body/型付き RHS
と各 capture の三座標を含む。型付き RHS の符号は、同じモデルで
計算する value を一意に定めることを先に証明する。その後だけ、元の
木が返す write と state に実在する保持行の符号が全て一致すれば、
各 output の fixed target と辞書が成り立つと結ぶ。独立の source
producer なしの任意の数字列を authorized write とみなさない。
