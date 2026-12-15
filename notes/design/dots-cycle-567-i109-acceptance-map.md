# I-109 の受入照合：5 つの固定命題と残る接続

対象は C556 の提案を採った I-109 の範囲のみ。**5 つとも固定本文を変えずに証明済み**であり、3 周の期限で未達として繰り越す固定命題はない。下表の前提を外した、全 source、全実装、または M1 全体の証明という意味ではない。C551 の一覧は当時の状態として保存し、この表を追補とする。

| I-109 固定（固定周 → 証明周） | 固定命題・確認先 | 成果を使う入口 | 自動で得られないもの |
| --- | --- | --- | --- |
| 1. GD₁（557 → 558） | [GD1FixedGoal](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74GD1FixedGoal557.lean)、[C558](../handoff/dots-cycle-558.md) | 実 source の有限 head / literal where、named type、出力なし、明示 capture の断片。正の wire → 既存 Ready、同断片の Ready → wire。厳密な bad capture は別の検査 | 全 GD、全種類の不成立理由。正の wire がないこと自体を拒否にしない |
| 2. G04Entry（559 → 560） | [G04Entry](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74G04Entry485.lean)、[C560](../handoff/dots-cycle-560.md) | 同じ current の CheckedTable、元 TypedInput と独立 PriorPhase、元要求根と guard。旧入力互換・混在拒否・signed の忠実な受理を五条件で証明 | 固定 Prop の Bool 証人は古典的。実行版の signed 座席は SignedContinuationExactOnSurvivors560 を受け取る。GD₁ だけから任意の CheckedTable を作る定理ではない |
| 3. 元 SourceLedger（561 → 562） | [OriginalSourceLedgerProducerGoal561](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalSourceLedgerGoal561.lean)、[C562](../handoff/dots-cycle-562.md) | 同一問題・同一要求に focus した独立な有限元イベント tape。元 raw 位置、実 issuer の完了印、同じ現行 grant を保つ。著者入力と release 入力それぞれに、同じ TypedInput と独立対応があれば ExactFor prior を渡す | 任意 frontend に tape があること、raw row だけで完了/grant を推定すること、対応する TypedInput や G04 の continuation を作ること |
| 4. G07/G08 供給（563 → 564） | [OriginalG07G08SupplyGoal563](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG07G08SupplyGoal563.lean)、[C564](../handoff/dots-cycle-564.md) | G07 は与えられた ledger に shared 選択・本体欄が存在する古典的構成。G08 は同じ元 ledger から報告に先立つ有限 catalogue を構成し、元 frame / where / B6 の順序を保つ。C507 を合わせれば SourceSupply522 を得る | 全報告を列挙する実行版 G07、一般の再選出、欠けた独立 lower の創作、未完了出力の発行、G04 の任意 signed continuation |
| 5. 実相 G03b（565 → 566） | [OriginalG03bPhaseGoal565](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74OriginalG03bPhaseGoal565.lean)、[C566](../handoff/dots-cycle-566.md) | 同一親の二つの元 unary where が独立 tape の同じ実 RHS を指し、before 非 alias、実 centerPair 適用、正規化 ordinary named fragment。実 after と元序数を読み直し、同じ根への strict return の存在が旧 after AliasCycle と同値。有限表で正の証拠を探して checker で再生 | 言語の負の判定、native / row / kind 一般、兄弟の安定化、任意 frontend lowering、モデルごとか全モデル共通かの量化 |

## 照合した接続の向き

- **C562 → G04:** C562 が出す ExactFor は「元イベントと後の TypedInput が同じ」という独立対応の下で得られる。C560 の前段で検査する roots・guard と、signed の意味を返す continuation は別。C562 の release 側が落とすのは、同じ issuer の完了印または同じ現行 grant を欠く場合であり、raw 行自体は消さない。
- **C507 + C564 → SourceSupply522:** C507 の三成分は既存の独立 ledger に適用する。C564 の二つの結論を足せる。G07 の「共有」は全報告に対する一つの選択・本体の供給の存在であって実行できる全 catalogue ではなく、G08 の「共通有限」は既存 exact frame / where と関連づける catalogue。G04 で新しい出所や完了印を生成するわけではない。
- **C562 と C566:** 同じ形の独立 tape を使うが、任意の tape から G03b の実 handoff・旧 before 非 alias を導かない。C566 ではその入力を与え、旧診断を輸送せず after を読む。raw Models の不変性と K2 の不変性は別。実例は片方向の比較では変わらず、二方向の実比較で元の子に初めて正の戻り道が出る。モデル間で何を「同じ戻り道」とするかの判断ではない。

## 再現と境界

[合わせて読む Lean 照合](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle567I109Acceptance.lean) では、5 命題を一つの依存閉包で同時に型・公理検査する。連言は監査のためで、上記の前提を削った統一入口ではない。G04 の signed continuation、C562 の独立入力対応、C564 の guarded 供給、C566 の任意 root における materialized option の一致をそれぞれ確認する。これらは元の固定定義・証明の参照であり、探索の意味の変更なし。

G20/G21 については [C551](../handoff/dots-cycle-551.md) の固定範囲から変更なし。I-108 の実端点・unused の制約、モデル量化未決は維持する。今周に追加の段・意味判断・一般の lowering を始めない。
