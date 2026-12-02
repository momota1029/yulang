# C590 | 再帰値の三スロットを同じ正則解で監査する

I-114 の元の直接再帰断片に限る。C582 の凍結 goal、C584 の実ルーター、
C588/C589 の正の File 入口は変更しない。一定の入力ではまず正則解を求め、
その後で書かれた where だけを検査することを保った。

## 三つの元スロットのモデル

- **actual_bottom_is_least_at_all_three_slots_together**。任意の ValueComponent と
  原の有限グラフ制約に適合する任意の正則グラフ・値割当てについて、実推論の
  bottom instance は return / RHS / item の各スロットで、全有限深さにおいて
  その値以下。三つとも一フィールドの無限記録に双方向の有限観測で一致し、
  他の同時最小解とも一致する。単一 item のみ、または同じ物理 ID の主張ではない。
- **real_scheme_joint_retraction_iff_raw_constraints**。適合性と、独立元グラフの
  各 root layer を同じ parameter graph に置いた一回の実 scheme の graft が
  全三スロットで元割当てと双方向に一致することは同値。
  各出力ごとに別々の例を選んでいない。別に return の一つの正則型 R を
  取って {field:R}≤R を満たすことが、それから組み立てた三スロットの
  raw 適合性と同値。逆にどの適合モデルもこの形式に三つ同時に観測同値。
- any/record-of-any/any は原制約では合法で同時最大だが、実最小解へ戻る
  比較は成立しない。int または str と再帰記録を union する二例はともに
  合法で比較不能。最小と最大の間に複数の具体的な観測型が残る。
- **reverse_edge_collapses_all_slots_to_the_independent_type** は負の対照。
  仮に raw の return→RHS を足すと、適合する全モデルは三スロットとも
  正則ループに観測同値である場合に限られる。実 bottom はその強すぎる制約も
  満たす。したがって最小の答えが同じであることだけでは、誤った逆辺を検出できない。
  仮の辺を実アルゴリズムやソースに追加していない。

## 同じ元 File を使う結合と対照

- **scoped_original_file_supplies_a_single_joint_solution_and_route**。
  Scope、元の再帰 operand、実呼出し、一意の書かれた method から、同じ emitted Tape
  の typed prefix・public File packet・実 infer・実 router を一緒に得る。
  その packet の raw equation 序数1は元の RHS、一方向の三本は元順、receiver と
  三 payload の物理番号は別。生の return→RHS は欠けている。候補やモデルを
  呼出側からもらわない。
- 元 ShowPack と Keep はともに (36,37,43) と同じ正則解。raw の別名辺は
  36↔43、RHS は 37→36 のみ。実解の構造辺は payload の各座席から
  next で36へ。物理的な自己戻りを持つ payload は36だけ。43は同じ正則観測
  だが自身へ戻らない。wrapper の四座席の観測同値類は、名義的 receiver と
  匿名 payload の二類。後者だけを実 regular detector が読む。
- 元の実ルートの計算は ShowPack の K2 が親 slot 2、Keep の正の where-free 選出が
  slot 3、enum の seed は再帰入口に入らない。元の Keep の正の File 受理と、
  元 ShowPack の source-positive arm の不成立も証明に適用した。
- UTF-8 フィールドキーは単射（257 進、0 を使わない桁）。
  異なる記録フィールドは有限深さ0の必須フィールド観測で両向きに区別でき、
  実 bottom の一般定理に持ち上がる。元 next と同じ長さの tail 対照を
  実ソースで再生した。元座席は同じ、field key は変わり、同じ元 where に
  K2 が達する。元 Tape assertion は true、links を空にした版は false。
  既存の tail の形式化と一般のレーベルを区別する定理は使ったが、
  それらを一つの巨大な具体展開に合成した試作は time budget を超えたので含めない。

## 変えていないこと

元の一つの recursive binder・単一 record field・tuple ではない単項 role の
断片だけ。すべての Yulang 型、一般 K2、関連型書込み、signed、G20/G21、C561、
Rust パーサ・型検査との一般同値は対象外。spec/統合/Rust/既存 checker、
固定C570/C582/C584/C589を変えない。


## 検証・反映

- Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc、lean -j 1 --trust=0 -DwarningAsError=true。公開基点 7d1af6f85a45be859f62200b46d89668cd9a73a6 の Lean tree cd9949dcf5f127cccfee2d47a86db1e4a2608b9c を GitHub と照合し、選択した依存 4,786 blobs を固定 manifest d31fc97d7417100f0623ad8050331c5c165208fb7c0da2d5f7c8622c512185c8 で照合。復元環境のため旧 cache を用い、必要な94モジュールを再構築（選択閉包 exit0）。初回先の広い試行でこの選択閉包外の二つの fixture が exit 137 相当、出力パスの試行は exit1。範囲を絞り直して復旧、残りの未検査範囲に合格を主張しない。
- 11新規 Lean と専用2監査は exit0。40公理照会は propext / Classical.choice / Quot.sound のみ。両中間公開の source を再取得して、別モジュールルートで厳格再コンパイル。選択上流13も同じ別ルートで再構築し、第1段を再生し直してから第2段を再生した。監査出力二本ともバイト一致。試作の巨大な next/tail の一体化だけは timeout (124) のため含めなかった。本案の二例の正式適用・ラベル一般定理・実 next/tail 回帰は通った。
- 厳格監査SHA256: d380646c4419ef62bd22af6a6d5bee64cc7d26bba8ed8564e0ba900d88a81201 / 19e31c5b2cae8825ce33ddf3255b9c2f0946cc7ae8525c586294b4b4925db1b9。Rust、全体 Lake、監督側 verify-lean は未実行。
- work/dots-main のみ。中間 e68a0a583873fdd0c1f15a5d1466fdafff1f0da2 と 76cbaa023f53ac74f5eff3aabed74a34597b0093。既存コードは集約 import 11 行の追加のみ。他変更は新規コード・監査・設計・報告・心拍。19 unique paths。固定: GeneralDeclarativeI65I74SurfaceA1Goal570 aa4f48d98a6b8bb03ccfb81e0ad5bca35bc3e5fc / GeneralDeclarativeI65I74SurfaceRecursivePrincipalGoal582 c33f30f6de3759e52434b6d9e468f45126132737 / GeneralDeclarativeI65I74SurfaceSolvedRootRoutingGoal584 9ac7d8e36f39249be384449a05b7fdbf4b5e6e0e / GeneralDeclarativeI65I74SurfaceWrittenFileReference589 986240c20b283ff61171354bd4fedc6c4f3b774c。
- 最終 ACTIVE I-114、統合 a42bcfac02c175e584ae0e18a448b766361a4755、inbox 047f8bc41fc5cf813c5ddaa91494555e3b44cef9。開始 2026-12-02T18:26:28.452Z、封緘 2026-12-02T19:16:36.324Z（50.13分）。前周 C589 正常終了、使用量枠は不明。次は新 inbox を読んでから、既存範囲の不足を絞る。質問ノートなし。

- lean/Audit/Cycle590I114JointValuation.lean ed21ef1d024a235e13c770141a55cfdf2ea1c737
- lean/Audit/Cycle590I114PhysicalSource.lean 3e1af4eac567a66a2f781b7ebc680d6fea4f3fc7
- lean/Yulang.lean 86f13db6a75bd1c9fcf26199e1093c78418c1d19
- lean/Yulang/GeneralDeclarativeI65I74SurfaceJointContrast590.lean 0a89568c3efa81f46b0db234445d243945c7b625
- lean/Yulang/GeneralDeclarativeI65I74SurfaceJointGreatest590.lean ee0ce68631384c0f66251df9d0c777cbb6fc84ea
- lean/Yulang/GeneralDeclarativeI65I74SurfaceJointInstances590.lean a47cc15ffd5e31cf86247946bcd1ebb9eadf739d
- lean/Yulang/GeneralDeclarativeI65I74SurfaceJointLeast590.lean 988a7942f943575e58586f3e46326e175b002010
- lean/Yulang/GeneralDeclarativeI65I74SurfaceOneAnchor590.lean b1a66614679be950ba2a9651daf7027e4d759314
- lean/Yulang/GeneralDeclarativeI65I74SurfaceRawVsSolvedPaths590.lean 7d17fcc6566bf0ca8e8a113ec6085b0b8cfdc02c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceReverseCounterfactual590.lean dfcf6dd9b7ac2ae54f7d977f1eaaad8668600e75
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceJoint590.lean a448060c37fd18bb21624950b180d0dd32ba83e9
- lean/Yulang/GeneralDeclarativeI65I74SurfaceSourceJointActual590.lean 789d712803b3bad81a44b7c91aad0ff13be395df
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrapperClasses590.lean 9fc9589bc8a5a90cc2146358e6839ad2af30218c
- lean/Yulang/GeneralDeclarativeI65I74SurfaceWrittenLabel590.lean ef0b0bdbde4c135ba47dded13723de1796fe281f
- notes/design/dots-cycle-590-joint-raw-valuation.md e34abc6b3fff6f69e2fb801e878dd3341cebe8c0
- notes/design/dots-cycle-590-physical-recursion.md d2e86055a266e3cc54e8e78ef88e855c4fb7331a
