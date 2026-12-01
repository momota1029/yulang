# C529 G15: 選出済みの元の where 節と支持森を分ける

- C443 G15 と §6.3。対象は元の G10 が選んだ実フレームと、同じ I72 State の独立な SourceTrace の局所規則・実子森。型が同じというだけで節・子を代用しない。
- データ側は実宣言 ordinal、実節 ordinal、literal Clause 全体、元の occurrence、元の lexical 単語から構成された引数区間と出力先を記録する。diagnostic tree は元の順序付き WhereForest、support は実際に選択規則へ供給する別の SupportForest。支持木を節、あるいは診断子に追加しない。
- 独立な前提は同じ候補を選んだ G10、原始ルールによる当該選出、有限の実子森と支持森。検査器はこれらからの実データと全リストを比較し、検査に成功した報告を前提にしない。
- 証明する固定 G15Goal：上記の任意の有限フレームと子について、各原典 ordinal と lexical 子が同じ位置で復元され、レポートはちょうど元の節列と診断木、支持を省略・混入しない有限 source trace を持つ。raw K2 を回避しない。G16 の sibling 書込、G18 の authorization／release、一般 solver は別。
