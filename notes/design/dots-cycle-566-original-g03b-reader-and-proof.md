# C566: G03b の after raw 読取りと有限札

I-109 段5の証明周 2/3。C565 の `OriginalG03bPhaseGoal565 : Prop` を同じ blob のまま証明する。この断片の入力は実 `withOrdinary before (centerPair a b)` を渡す元手渡しと、正規化 ordinary named-operand であること。証明は渡された after の raw snapshot だけを読み直し、before 診断を再利用しない。元手渡しを任意のフロントエンドから作れるとは主張しない。

- Reader: after の intervals・var-var 比較・raw Eq の両向き・ordinary `shapeOf` の live child を列挙。実 raw ordinal と構造 live slot を保存。式の左辺が孤立しても頂点として残し、元子リストの全 request と原 ordinal を `zipIdx` で残す。元 request の actual point の根は既存 `readPoint` で読む。
- Logic: 有向 interval/comparison slot の有限路と旧 `Bound` が同値。一方だけの bound は alias 札にしない。二方向の bound 路または実 raw Eq による alias を経て、少なくとも一つの実構造辺を通って元根へ戻ることと、同じ after の旧 `AliasCycle` が同値。最後の alias と構造を含まない経路を区別。
- Checker: 元 request ordinal と point の実根を読み、札の各辺の起点・印・終点を検証。最終根が同じで strict が真の場合に限り true。すべての元 point child について札の存在 iff を合成。入力札が false だったことから safe/reject を言わない。checker は札を**照合**する。全 wire を実行時に探索するアルゴリズムや全ソース／兄弟の安定化はこの定理ではない。
- I-108: nominal/unused の位置、他 kind、仮の中継区間・ambient 被覆、モデルごとか共通かの判断、Yulang2 実機の完全一致は扱わない。
