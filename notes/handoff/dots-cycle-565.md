# cycle 565: G03b の実相遷移の固定目標

I-109 段5、固定周（1/3）。[OriginalG03bPhaseGoal565 : Prop](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG03bPhaseGoal565.lean)（blob `18609ef20f8c42d504c32b0d3df7bdaee49b7e6c`）を `0394cf52e439fd14ef8a70b61970886d23246eb4` に固定した。[設計・範囲](../design/dots-cycle-565-original-g03b-phase-goal.md)。**命題定義だけ。証明・公理化・実装はしていない。**

## 固定した量化

- 任意の元 `FullProblem`、独立 `OriginalFiniteSourceStage561`、元 `ParentSelection`、実 `before,after` に対し、同 role・別 ordinal の元 literal where 二点が独立 author tape の同じ実 RHS を読み、before では raw Alias でないこと、after が実際に `withOrdinary before (centerPair left right)` であることを一回分受け取る。C453 の実操作は raw equation の書換えでなく二つの `tyLe` の追加。before の報告や、all-fit の等しさだけで after を仮定しない。
- 最初の範囲は正規化 ordinary named-operand。変数の比較・有向端点対、変数等式と、旧 `shapeOf` が読む非 nominal の primitive / live record / variant。after の真の頂点、raw row ordinal と live slot つき実辺、元子の順序と完全 request が一致する一つの有限 graph を求める。影響先だけに絞らず、同じ親の全元一地点子を量化する。
- 必要な check は、実元位置と実根が揃い、有限 wire が元の等式か実両方向の bound 路を経由して、同じ根へ少なくとも一つの実構造辺を含んで戻るときだけ true。元子ごとに、こうした有限 wire が存在することと **after の** `AliasCycle after (observed after)` を同値にする。これは固定予定の健全性／完全性であって達成ではない。札なしから言語上の拒否や安全を出さない。
- I-108 に従い、実際に分解済みの端点だけを読む。native nominal の unused 位置は旧 traversal では読まず、この入口は native / row / kind の一般 lowering や未正規化複合形を扱わない。中継区間、ambient 被覆、モデルごとの／全モデルで共通の経路の選択、兄弟全体の安定化、言語上の表示位置は扱わない。C454 の同相 G03 を書き換えない。

## 検証・次

- 公式 Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）で新規定義と `#check/#print/#print axioms` を `lean -j 1 --trust=0 -DwarningAsError=true`、exit 0。GitHub の固定バイトを再取得し、同一 Git blob を別パスで再検査して exit 0。型照会の出力完全一致 SHA-256 `05c46544b3c7522289da783c60d74b781578868fdc0c9a3a59f171cb790aeaa4`、標準公理のみ。既存依存 4692 件は照合した同一 blob の成果を再利用。
- C453 の公開された scope fixture と C454 の同相例の固定バイトを別々に厳格再検査し、両方 exit 0。16 既存照会は標準公理のみ。C453 はモデルを保存した一回の `centerPair` でも、旧安全点に新しく root return が出る対照。**新しい完全型の適用証明はまだない。** spec §6.3、§10.14.1–2 と旧 `work/dots-audit` X5/X6 を参照。旧 X5/X6 は構造 variant head の parser/lowering までで実機による G03b の確認ではない。全体 Lake、全体 gate、Rust、実機は未実行。利用枠は不明。
- 実開始 `2026-12-01T17:28:32.600Z`、報告 `2026-12-01T17:40:03.052Z`（約 11 分）。権威 `0c5b2ed8d0c65dd211f3e07731d829c4e1cfb714`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-109 inbox `36b2494192f2ea370f261d712f02599f9d6f04dd`、前回 C564 完了を確認。開始心拍、約10分の固定と心拍、本報告と完了心拍。新規定義1、設計と索引、集約・公理照会各1行、報告と心拍だけを `work/dots-main` に反映。非 force、質問なし。
- 次周は最新 inbox を読み直し、固定本文のまま、まず after の実 raw 頂点・ordinal 付き辺と元位置の列挙を証明。それから listed raw path と同じ after の `AliasCycle` を接続する。C567 の報告まで。証明周の今後も G20/G21 の追加調査は始めない。
