# C491: 固定 G05Goal の節と二段証拠

C487 の G05Goal と C488 の tag dispatcher は同じまま。二段入口は既存 checker に対する分解であり、言語の新しい拒否規則ではない。

1. **旧タグ互換**: C488 の旧 Bool と crossed tags はそのまま。二段入口が比較するのは新しい報告タグだけ。
2. **正確さ**: 固定 receipt は元の旧 root check、現在の需要座標、全可視候補の元登録順と全 path を再検査する。raw packet に載るキー列は再検査された計画そのもの。正確な独立 visit scope 下では全符号は一意で、報告または局所 token の違いに依存しない。K2 なら実元候補・元引数と同じ State の各 FitsFull モデルで通る有限 constructor return が付く。局所判定の独立性と各モデルでの意味は G05ExactLocalProtocol487 と model-evidence 仮定の下で旧定理が保証する。
3. **有限証拠**: scope が正確なら元根＋全候補 tape を局所判定なしに生成して再検査できる。任意の既検証 receipt に後付けする局所証拠について、独立に厳密な報告であることと完成できることが同値。判定を符号化する emit 決定関数が独立な局所 verdict を網羅する場合は、同じ主張を実行可能な二段生成でも得る。emit は判定を選ばず、元 tape と根は上書きしない。

固定 receipt は利用時の p、gd、pos、rel、coords と permit で再検査する。中間値の積型や利用者が渡す raw receipt そのものを authority として信頼しない。元の実訪問集合が変化して古い receipt が合わないときは、局所 token を差し替えても再生できず、言語の K2 拒否とは区別する。入力から独立な許可・局所意味を compiler が作る仕事ではない。G04Entry には戻らず、今回 G05Goal を結合した定理は宣言しない。C492 の期限を維持する。

局所 emitter は報告の元順・ordinal・判定だけを使い、観測キー列のシリアライズは入力にしない。キーの所属と判定、priority が同じ報告に対する最終生成は、受理 Bool だけでなく Option の有限 wire そのものが同じになる。不足キーや偽の判定・priority が同値だという意味ではない。
