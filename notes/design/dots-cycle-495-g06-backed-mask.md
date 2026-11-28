# G06: 実の裏付けからだけ同じ tail 名を再利用する (cycle 495 C)
 
元 origin/実 head 行の確認と、任意の Supported の元 tail 座標の width spine は別の入力。実行可能な shape 情報にどの lexical name を使うかを見る。元行を同じモデルで評価し、全 probe に対する mask とその元 tail 値の同値を、元 spine に外のラベルが残っていないかと同値にする。元の label が hidden なら raw tail から復活させない。未知の tail に型を選び直さない。Supported の全ての行に含まれる実 spine なら既存 Ready の事実を与えるが、親の選出、where の発行や associated output の完成とは別。
