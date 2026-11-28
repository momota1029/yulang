# C492: 閉じた契約と、残した境界

- 変更せず固定していた G05Goal のすべての節を、同じ arity-aware C488 dispatcher で示した。元の visit protocol、局所 protocol、FitsFull 上のモデル証拠の前提は残る。報告を与えた場合の健全性と有限証拠の存在であり、compiler が独立な許可や局所意味を導出するという新命題ではない。
- 局所 protocol の健全性と証拠を供給できる向きを分離した。健全性には decoder が認めた verdict の独立な意味が要り、全ての意味を encode できなくても通る。一つの報告の有限証拠化には、その報告に実際に現れる非循環候補の verdict を encode できればよく、別の入力での decoder の健全性までは使わない。各モデルへの証拠も、すでに正確で受理済みの wire の元 slot にある実際の token に対する解釈だけで全報告の証拠と同値。
- 任意で有限 menu を使う場合、元の候補 index・登録 ordinal・宣言・既に求められた verdict に対応する token だけを探索する。既存の unrestricted decoder の受理を保つ。正確な報告なら、有限 menu から wire を生成できないのは、実非循環 slot の少なくとも一件に対応 token がない場合に限る。menu を増やすと同じ報告の証拠存在は保つが、選ばれる byte 列の同一性までは言わない。
- K2 の実訪問判断は局所 menu と別。安全な rival の token が不足して完全報告を作れなくても、元候補 tape だけからの実 K2 が消えるわけではない。これは検証できる証拠の境界であり言語の新しい診断規則ではない。
- G04Entry、一般 matcher、辞書選択、全体の NoFalseRejection A はこの証明の結論ではない。新しい行へ先回りしない。
