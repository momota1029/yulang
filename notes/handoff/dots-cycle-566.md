# cycle 566: G03b の固定した ordinary 実相目標を証明

I-109 段5、証明周 **2/3 で達成**。C565 の `OriginalG03bPhaseGoal565 : Prop` は blob `18609ef20f8c42d504c32b0d3df7bdaee49b7e6c` のまま。証明は [fixed_original_g03b_phase_goal_holds566](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG03bWireCheck566.lean)。補助（健全性・完全性の G03b 側であり、M1 全体の iff や主型性ではない）。

## 証明した範囲

- 任意の実 `FullProblem`、独立元 author stage、元 `ParentSelection`、一回の `withOrdinary before (centerPair a b)` と固定範囲の正規化 ordinary named-operand に対し、実 after の全 raw 頂点と辺を枚挙。区間、実 var-var 比較、raw Eq 両向き、primitive / live record / variant の実 live slot を保存。完全な元 request と元 ordinal を保持し、すべての元 unary point を実 roster から読む。raw ordinal と列挙後 array slot は区別。
- 有向区間・比較の有限 wire と旧 `Bound` が同値。弱い alias は raw Eq または**両方向**の bound wire。実構造辺を一つ以上通って**同じ元根**に戻る証拠の存在と、同じ after の旧 `AliasCycle` の同値を証明。checker は任意の supplied wire を実元 request と実 slot から検査する。
- [実相差分](../design/dots-cycle-566-actual-phase-boundary.md)。新しい二辺を実 raw ordinary の末尾に追加したと同定。既存正の wire は明示的 slot 移送で保存され、before を受理しなかった元根の新規正の wire は少なくとも一つの追加比較を実際に使う。独立元 RHS 行の一致は raw `Models` を保存するが、raw Alias / K2 を保存するとは限らない。
- [有限正の探索](../design/dots-cycle-566-finite-positive-search.md) と [具体表の実行入口](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG03bMaterializedSearch566.lean)。有向 bound 表と `(center,strict)` の二層の有限経路表から wire を得て、元 checker で再検査。任意 finite graph と元 ordinal で証明用の探索と具体表が返す Option は同じ。固定 ordinary after の元 point で、その存在が旧 K2 と同値。最短性・一般規模の性能や、none による言語上の安全・拒否は主張しない。

## 実例と検証

- 新しい ordinary variant fixture は C453 の元 list header 形だけを使用し、古い nominal raw 行を閉領域に算入しない。独立 tape の raw 3・4 が同 RHS、実元 ordinal 0・1 の中心 1・6、before で非 alias。中心6は before で非 K2、片方向比較だけでも非 K2、実 after で strict return。有効な同一 raw model を両相に明示した。3番目の元子中心4は別の正の旧 escape 札で非 K2。返る wire、範囲外、構造無し、片方向・逆順、旧 slot の無修正再利用を区別。具体表の Lean `#eval` は順に `[true,false,false,false]`, `[true,false,false,false]`, `[true,true,false,false]`、after の元子1は `some (true,[10,5,4])`。別の小グラフで kernel reduction、独立参照の合成192グラフ・768位置は不一致0。合成試験は実コンパイラの代用ではない。証明用の関数表で行った任意の実行補助は4分制限 exit 124、具体表と厳格証明は exit 0。
- 公式 Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`lean -j 1 --trust=0 -DwarningAsError=true`。新規12モジュール、5つの監査、固定目標の公開バイトおよび既存の主要10依存を再取得し、Git blob を照合して別の .olean ツリーで再検査、exit 0。公理照会37+5件は標準のみ。前半出力 SHA-256 `e374f01bf6385e38ba4b37c6cb8f634c4307de26594d1f130d0819a193e8f04a`、具体表・kernel の再検査 `2420611a98b51f0badd4f9459abecbef7eed7355cd5b76ebb0a9f6a42c423103`。初期依存閉包4693を照合、残る既存依存は同一 blob のキャッシュを利用。全体 Lake / 全体 gate / Rust は未実行。利用枠は不明。
- 旧 C453 の実 scope fixture と C454 の同相境界を参照。旧 Yulang2 の X5/X6 は構造 variant を impl head に置く段で parser/lowering に止まり、新 proof が Yulang2 実機で通った意味ではない。実 fixture の raw `Models` と全モード `FitsFull` も区別する。

## 公開・残り

実開始 `2026-12-01T18:33:17.115Z`、終端報告 `2026-12-01T19:06:39.545Z`。権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-109 inbox `36b2494192f2ea370f261d712f02599f9d6f04dd`。C565 正常終了 `f897f8b66f0dd44bec4ef341355e298cd6df8290` を確認。開始、約10分・20分・30分の心拍と検証済み中間公開、終端心拍。追加12モジュール、個別監査5、設計4、集約と root Audit は追記、報告と心拍を `work/dots-main` のみに non-force で反映。権威枝は前の共通基点から inbox のみ更新、規則は最新を採用。旧 Lean 本文・凍結文書・モデル量化は変更なし、質問なし。

固定した G03b 部分は残りなし。任意 frontend lowering、全 native/row/kind・未正規化複合形、兄弟全体の安定化、言語上の負の判定、モデルごとか全モデル共通かの K2 と G20/G21 残件はこの範囲外。次の周は最新 inbox を読んでから進め、追加段は勝手に始めない。
