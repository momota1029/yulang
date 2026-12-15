# C572: 元の parser 四本が回復0。I-112 の固定修理段を証明

実開始 2026-12-02T00:31:07.285948+00:00 UTC、報告時 2026-12-02T01:22:17.153Z（51.16 分）。25分以内に固定5節と全入口の主な検証を終えたが、同じ三段 source の適合モデル、S1 の元位置と補間の確認、公開 bytes の再監査と凍結済み実例の再適用には25分を超えた。

開始正本 `dafc59e8f459012345123c374858ff30c7712323`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-113 inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`、Lean tree `4acfaa8e921b57571fe5b410f969c760bf1c83e7`。C571 は完了、復旧なし。終了時正本 `dafc59e8f459012345123c374858ff30c7712323`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`。

## I-113: 元の四本と現行仕様

[全四本の再生・span・仕様参照](dots-cycle-572-parser-replay.md)。元の **`(list 'a)`** のまま 4/4 で Error / Missing / Invalid / 構文回復 / 診断が0。ShowPack と Keep の外側は単項で、括弧内の `list 'a` は一つの適用。where、member、RHS の直接の親と byte span を保持。別対照の三表記は単項、括弧なしは二引数のまま、いずれも回復0。元 parser は変更せず、同 pin の 221 blobs を照合。公式 Rust/Cargo 1.100.1、`cargo run --locked --offline -p yu-syntax --example dots_assert_572 -- <元4本>` および既存の `cargo test --locked --offline -p yu-syntax --lib impl_head_`（6件）とも終了0。C568/C570 の参照は現行の §4.2、§6.2–6.4、§10.14/10.21、章6末 K2（§6.5 は cast）に引き直した。型付け・曖昧性診断・K2 の実装確認ではない。

## I-112 修理2/3: 固定5節と実例

C571 の固定 blob `6579d49c9655ac524a10898677744398df06887b` を変えず、`full_original_repair_stage572 : OriginalRepairStage571` を証明した。名前空間 `Yulang.GeneralDeclarativeI65.I72.I112Repair571`。

| 節 | 主張・範囲 |
| --- | --- |
| G13（健全性・完全性） | `reopened_G13_preserves_the_actual_repetitions572`。任意の元変数 frame と対応する repeated row で、元順 tape の iff と、全旧 fit 上の同一 binder center 条件。実5引数で反復3箇所。 |
| G14（健全性・完全性） | `reopened_G14_preserves_the_same_prefit_model572`。任意の元 record frame の全出力の順序・mask/channel/target と、各旧 fit の bounds・同じモデルでの書込み後の iff。実3出力、同じ前状態を満たす二つの異なるモデル。 |
| G16（補助・健全性） | `reopened_G16_checks_the_routes_at_that_frame572`。任意の同じ frame の元 where trace と非空の経路列で診断・経路列を照合。全旧制約と全追記行を保持し、各経路の両側が同じ追記後モデルで成立。実二経路。全可能経路の生成は主張しない。 |
| G20（結果の健全性・完全性） | `reopened_G20_checks_the_original_ordered_result572`。任意の元 `Elected` と offered report で、元 trace の tree・verdict の子・順序付き全 writes を個別照合。実 where 子を辿る `encodeElectedResult572` は凍結した元結果と等しい。support 証明は表示する子にしない。 |
| G21（元構文の健全性・完全性） | `reopened_G21_checks_the_original_result_and_written_pattern572`。同じ結果比較器と、任意の元状態・需要・四番地・site・raw・wire の独立な lowering iff。実の候補・引数・端点／issuer と実 child、kind/arity、basic literal/unused または共変 row の意味を結ぶ。同じ二端点は全旧 fit で成立。一般の複合 pattern へは広げない。 |

[全8本の実適用](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Audit/Cycle572I112ActualApplications.lean)を証明済みの固定段そのものに対して型検査。実二子・三書込みの元結果を受理、writes の消去・逆順、verdict 子、診断 tree 子の入替を拒否。C571 の四位置の raw 正例も受理。同じ元 site に違う子を申告する場合と、同じ int 端点を持つ別候補の実 bool 子も拒否。この四位置の **invariant rigid** 正例が旧 named `SourceHead` に入らないという既知の境界は残る。

[全入口の設計](../design/dots-cycle-572-elected-result-and-raw.md)。二つの全入口は任意の元 `Elected` を受け、同じ可視 ordinal の exact report と非空・全件・元順の window を照合。G20 はその宣言と実端点・比較を、G21 は実 child と両端点の意味を元の全 fit に戻す。G21 は任意の slot 意味を差し込めない。選出済み元 trace、G20 の ordinary supply、明示した局所 K2 境界は残す。旧 checker や固定命題は編集しない。

- 別の本物の混合例（共変 row、unused value・row、異なる二端点、元の型付き書込み一つ）では、**同じ元選出**で G20/G21 が受理。書込みだけを消すと両方失敗し、空の G21 roster、異なる row binder、G20 の違う原 row fact も失敗。コンパイル実行 `(true, true, false, false)`。
- 三段すべてが実 declared の別 G20 例（outer invariant、middle covariant、inner contravariant）でも、元型付き選出、非空の元書込み、実窓の64葉を通し、書込みの消去・一つの crossing 欠落を拒否。コンパイル実行 `(true, false)`。同じ実状態を満たすモデルと二端点の意味を確認、native center は無い。深さの K2 補助は**有限 native のみで追加 ordinary 構造辺なし**。既存比較で深さが同じ、実 active value 辺で下がる。この実例で一般の raw K2 やモデル量化は決めていない。

## 検証・残り

Lean 4.35.0 `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`、`lean -j 1 --trust=0 -DwarningAsError=true`。焦点閉包 5,133（照合した既存 4,967、新検証166）。専用5 Audit、新10モジュール、全15追加 Lean を GitHub の同じ bytes から新しい olean に再生し、5監査出力とコンパイル実行出力が一致、終了0。公理監査46件は標準 `propext` / `Quot.sound` / `Classical.choice` 内。独自公理・`sorry`・`native_decide` なし。全 `lake build` と `tools/verify-lean.sh` は行っていない。Yulang2 は[既存 X1/X7–X11、ROLE-MORE-003/004](https://github.com/momota1029/yulang/tree/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit) と照合（旧宣言 where と実 body 需要の違い）。新旧実行の同値は主張しない。使用量枠は不明。

`work/dots-main` の主な checkpoint は `b08e4457cb1b3f58f6df46acaaa0399df09ce614`（固定修理）、`2445a8a04b1289c5bd12a2f6e34dfa88397e019e`（全入口）、`6989325e6d895197489c01fee017bfb4c7f55a67`（三段の適合モデルと S1 事前照合）、`71dcc1eaa140285d18b18df69254d272f838fab6`（全実適用）。既存 Lean の変更は集約 import の10行追記のみ。parser、spec、統合枝は変更していない。質問ノートなし。

次は I-111 **S1** の固定命題と全入力前提を同時に満たす例。[元位置の事前照合](dots-cycle-572-s1-cst-scout.md)は UTF-8 と実重複候補を含めた。[補間の境界](dots-cycle-572-body-interpolation-scope.md)では同じ span の `"%{u}"` も固定 `SyntaxScope` に入るが、実 CST は補間で、現行 §3.1 では `Display` を使う。S1 は元 bytes と owner を落とさず、S2 で平文と補間を区別する。固定命題が偽とは言わず、その範囲を黙って狭めない。S1 の固定・実装、任意の表面ソースからの選出、I-111 の最終 A・K2 対照は未証明。signed lane・古典的 G04/G07 供給・言語意味の選択なし。
