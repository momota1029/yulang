# C540: 著者指定ビューの同一場所制約を行包含へ移す

入力は元の current.visible の AuthoredNominal の全有限リスト。先に実際の Views が存在することと、同じ place にあるすべての行の具体的に評価した Value（tag/name/引数）が等しいことの iff を示す。representative はリストの最初の同じ place の行で、モデル選択を意味論には用いない。

次に、同じ place の組について tag/name と引数列の形を検査し、同じ引数位置の unary row (.empty / .var) を双方向の .rowLe に移す。違う place の組は何も要求しない。value については同一の値構文の対応だけを独立した拡張とし、結合行、異種引数、異なるヘッダ・長さは未対応として区別する。独立な判断は実際の Stored Value の同一性であってコンパイラ出力そのものではない。

目標: 任意の元の Model assignment と有限リストについて、コンパイルに成功したとき、全生成辺を満たす iff その assignment を変えずに全 visible の意味を満たす Views が作れる。さらに元の Fits とコンパイルした通常辺に対し、他の成分を保つ範囲でモデルを双方向に移す。旧 Fit の存在を仮定する scoped sign は既存の有限 worklist を再利用する。拒否する shape は全言語の型エラーや K2 診断ではない。G08/G10 には触らず、K2 の仕様選択はしない。
