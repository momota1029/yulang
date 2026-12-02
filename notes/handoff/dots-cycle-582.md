# C582 | C581 の型分類を証明し、I-114 の正則求解を別段として固定

## C581 を変更せず証明

不変の SurfaceSourceTypedSnapshotGoal581（blob 7a53abfdcf190e3c6fe773fb3616090c8c5e37a8）を frozen_source_typed_snapshot_goal_holds で証明した。sourceClassifier は予約 list key と、16 以上の実 statement key、その他を分ける。任意の File・key・分類について、実 lookup の成功は WrittenTypeClass と両方向で一致する。

元の SyntaxScope / CallAt / Original where receipt と実 enum の綴りがある任意の入力で、実 S1/S2/S3 の一回の実行から、実親 list / enum の別々の型出所、指定 raw 0 / 1、where と enum の同一 item point を得る。元 seed、二つの rival impl、二つの method role で一意の root がない実例に、証明済みの同じ固定命題を実際に適用した。型の出所の証明であって、旧 C456 の flag、C561 input、候補選出を作っていない。

## I-114 の正則求解

1. **固定。** SurfaceRecursivePrincipalGoal582 は、実 Tape と exact S2 の元再帰 operand・実 RecTyping 行・raw ordinal 1 の record・元三 edge を入力とする。元 slot は単射で保ち、片方向 RHS → 戻りを逆向きに増やさない。実 RegularSchemeInference.infer で得る scheme の bottom instantiation について、(a) 元制約の健全性、(b) すべての適合モデルの同じ item 以下であること（全観測深さ）、(c) 独立な T={next:T} と相互部分型、を分けて要求した。これは正の一項 record 断片で、一般の §10.21 の「全 instance を表す scheme」を単一の最小解に置換する主張ではない。固定の周なので**この命題全体には証明を付けていない**。
2. **実入力。** [loop 0].show_pack () と [loop 0].keep () の exact S2 結果は、元 slot (ret,rhs,item)=(36,37,43) と同じ実 next label を持つ。両者の全前提を Lean で示し、固定命題を仮定としてそれぞれに丸ごと適用した。実 where receipt は ShowPack に一つ、Keep には零。これはまだ候補選出や K2 ではない。
3. **独立な補助定理。** 任意のこの三 node payload で元々の三 edge を保存し、slot の異なる剰余で単射を示した。独立な宣言的モデル T={next:T} は元の制約を満たす。任意の適合モデル M で record(next:M_return) ≤ M_return を元 RHS の構造と片向き bound から得て、深さ0の bottom と record の共変性の帰納で T ≤ M_return、さらに元 return→item から T ≤ M_item。any に逃がすモデルも元制約には適合するが、実 T 以下でない（深さ0）ので主要な値ではない。適合モデルすべてを同じ T と同一視していない。
4. **実 solver の検算。** 両実 prefix からの component が同じ solver 入力であることを確認。return/rhs/item を 0/1/2 とした exact cache は [(2,2),(0,0),(2,0),(1,2),(1,0),(0,2)]。実 infer はその cache の scheme を返し、逆向きの raw return→rhs を補っていない。有限深さの bottom instantiation の試算には同じ record の重複 union と bottom/top の交差が残る。全深さの T との同値と、任意の対象 Tape からの実接続は次周の証明。

## 次

固定した新命題を変更せず、元 Tape の実 lowering・exact solver・bottom instantiation の観測を接続する。まず独立な T との相互部分型を全深さで示し、宣言的な健全性と主要性を分けて完成させる。その後にのみ、ShowPack の実 next が同じ解いた根に返る K2 と、Keep が中身を観測しないことを扱う。C561 / StageCorrespondence / ledger、候補選出、K2、最終 NoFalseRejection は未完。旧 nominal list に共変 flag を挿入せず、端点/unused および signed lane の制限も維持。

現行 spec §10.21 の finite graph / regular model / scheme の分離、§4 の部分型、§6.3 の where を照合。I-114 で integration は更新されたが Lean ツリーに差分なし。Rust parser は同一源の C572 既報を参照し、今回の新規再実行はなし。旧 Yulang2 の X8/X9 は正則再帰解と K2 を実現した証拠とは扱わない。

[型分類・I-114 の設計と検算](../design/dots-cycle-582-source-typing-and-regular-solver.md)

## 検証と公開

- 10:30 UTC 枠。記録開始 2026-12-02T10:32:44.389Z。封緘時 2026-12-02T11:22:55.099Z（50.18 分）。正本 a42bcfac02c175e584ae0e18a448b766361a4755、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-114 inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9、終了時 ACTIVE。前回 C581 正常終了。今回環境は復帰後に公開済みの依存を復元。
- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc。焦点依存 4,751 exact source blobs、うち 4,692 reuse と 59 strict rebuild が通過。依存 manifest SHA-256 d6a35d5fa17413fbdef15bb5153c0b991ac63c38b947e9e04514078c2893259d。6 新規モジュール・4 専用監査を lean -j 1 --trust=0 -DwarningAsError=true で検査。公開版 blobs の別根での同一バイト再生も全成功。17 宣言は標準公理のみ。全体 Lake build / verify-lean.sh は実施せず、使用量枠は不明。
- 検証ログ SHA-256:
  - Cycle582I111SourceTypedSnapshot: 9cb972eaca2b0d2adf9e04b16e77a291a3e747c369f7e79605b9d6e46ad494df
  - Cycle582I114FiniteCache: 1ebb940f3471107383abb78df6e22e63964ac7d090937045f897024968b18540
  - Cycle582I114PhysicalComponent: 198113f037935bfbdd2f5b16e461cc1eb873cc0aeea6e8b7df29287688b4813f
  - Cycle582I114RecursivePrincipalFreeze: 5c5862ad4a28718e4c8ebde9cf8816c6e6885d0289bf7aeed1f774e76aacf7a2
- 中間 commit: 667ae957733954b63de7911be6f92f1afa9fd363、4a1237a98c7ba825cf4e57e245608014e346358c。work/dots-main のみ 15 差分。既存 Lean は集約 import 6 行の追加だけ。統合・spec・Rust は変更せず、質問ノートなし。

- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceTypedSnapshotComplete582.lean f7b7d375d40ee3fb2b75bd04f14e8adf794a9284
- lean/Audit/Cycle582I111SourceTypedSnapshot.lean 0710ad1c247bafb6321bf08bd828a40844b60989
- lean/Yulang.lean 5cd7db936a3833d1de4b2cdb0d2cb73cb81f2b86
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePrincipalGoal582.lean c33f30f6de3759e52434b6d9e468f45126132737
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePrincipalPositive582.lean 1569149a630ce01a88b33b96dbef0012179ecd81
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveLeastObservation582.lean 2e1f41dd91a4065222799c7b970da80f78f486b2
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursivePhysicalComponent582.lean 35e4d5a9ca4f72f7a783fdca9714df9d8c099487
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRecursiveFiniteCache582.lean d0976fea09f42c2e72fc9d336184c466b517c882
- lean/Audit/Cycle582I114RecursivePrincipalFreeze.lean 00865879abca14b25e08a5c4954d8f7defdf08c6
- lean/Audit/Cycle582I114PhysicalComponent.lean 6dd61dddd106ce1363b38b0893d612ede38676a6
- lean/Audit/Cycle582I114FiniteCache.lean 2f1fd653b3b7ef247bd5c723ccb201d0ab39de1a
- notes/design/dots-cycle-582-source-typing-and-regular-solver.md 11628c4f2fb120b930941fa2222a73bb2ad50304
