# C582: 元の型分類を閉じる範囲と I-114 の求解境界

C581 の SurfaceSourceTypedSnapshotGoal581 は変更しない。classifier のデータは元 File と key。予約 list key、key i である enum の実 statement ordinal、それ以外を分ける。判断は WrittenTypeClass。実行は atStmt の単純な参照で、lookup の iff を任意の File/key/分類で示す。元の where receipt と enum だけを対象に、実 S1/2/3 から二本の raw row と物理点の一致を証明する。旧 compiler flags や候補選出は作らない。

I-114 の正則主要型の求解は raw S2 と型付き K2 の間の独立段とする。入力は実ソース由来の receiver・item・戻り値・RHS の各 node、実 record 次子、元端点 edge。片向きの edge を変更しない。公開する目標では健全性（出力する正則モデルで元の全制約が成立）と主要性（この共変の断片で同じ出力の任意の適合解への比較、または §10.21 の instance 同値を正確に区別）を別にする。出力の観測は有限の全深さを使い、solver の成否や K2 を意味の定義には使わない。ShowPack と Keep の二つの実ソースを非退化例とし、同じ正則型を観測するか単に捕捉するかは別の下流判断として残す。

## I-114 の固定入口

SurfaceRecursivePrincipalGoal582 は、実 Tape と exact S2 prefix の元 recursive item・実 RecTyping 行・raw ordinal 1 の record・元の三つの interval を前提とする。lowering の出力は三つの別の元 slot と実 next label。その slot 写像は単射で、三 edge を元順に写す。例えば実 37→36、36→43、43→36 を、36→37 で増強しない。外側の list の nominal 同定や body/effect はこの三 node 段の対象外。

計算は RegularSchemeInference.infer の同じ三 node 実呼び出し。出力は bottom parameter で作る正則グラフ（bottom は自由パラメータであって戻りの置換ではない）。健全性は全三 node と元 edge の RegularNestedModels.Models。主要性は、任意の正則適合モデルの同じ item の値に対して、全有限深さで得られた値がその部分型であること。この「最も情報を落とさない具体的な値」は正の一項 record 断片に限定し、§10.21 の全 instance 同値を反変や行を含む一般領域で単一最小モデルに置き換えない。独立な一状態の T={next:T} と観測ごとの相互部分型も要求する。

ShowPack・Keep の両方に固定ゴールを実際に適用し、同じ三 node になる。前者のみ実の where receipt が一つ、後者は空。この違いはまだ K2 や選出ではなく、後続段で使う実ソース側の説示。

## 次に閉じるための検算

実例の型ラベルを入れた既存 solver の単独計算では、Fin 3 の順を return/rhs/item とした cache は [(2,2),(0,0),(2,0),(1,2),(1,0),(0,2)]。戻り→rhs は無い。bottom で instantiate した有限観測は record に同じ record の重複 union、bottom/top の無害な交差が付く。これは試算で、全深さの等価性や lowering の証明ではない。

独立に、T は元三 node の正則モデルである。また任意の適合モデル M で、任意の深さの record(next:M_return) ≤ M_return は元 RHS node の構成と元片方向 edge から従う。同じ record label の共変性と深さ0の bottom からの帰納法で T ≤ M_return、元 return→item から T ≤ M_item。全適合モデルが T と等しいとは言っていない。この補題は solver が T を返したとは言わない。次は実 graph の cache と bottom instantiate の式を正確に接続し、重複 union/交差の相互部分型を全深さで消す。その後にのみ K2 の実 edge 構成を扱う。

実例の六辺 cache と実 infer が返す scheme 自体は、この後 Lean の kernel でも照合した。二つの exact S2 prefix の component がその同じ実入力と定義的に一致することを専用監査で照合。まだ scheme の bottom instantiation と独立な T の全深さの一致は証明していない。別に any 戻り値の assignment が元制約に適合し、深さ0で実 T 以下ではないことも、この段と同じ RegularValueTypes の観測で証明した。
