# C580 | 元 where 引数の固定目標を閉じ、旧 compiler の不足を分離

I-111 / I-112。C579 の固定命題 `SurfaceNominalWhereGoal579`（blob `fe95a5a8cacfc79635be496738591d68691ba5ee`）を変更せず、`Complete580.frozen_nominal_where_goal_holds` で証明した。任意の File・実呼出し、元の SyntaxScope と CallAt の下で、C574 が実際に出す tape を C576/C578 の実行器で読み、その結果と元位置の独立判断 `Original` が両方向で一致する。候補の選出、型の適合モデル、CheckedTable を呼出し側の仮定にしない。元 seed の前提全体を同時に満たす非空の正例に、閉じた固定命題を実際に適用した。

## 証明した境界

1. `first_receiver_of_actual_prefix` は元 receiver が配列0にあり、nominal の実引数変数から実 slot (itemType q) を読むことを示す。行 payload の後方検索をしない。`receipt_sound` は同じ元 registry ordinal の declaration と書かれた method を使い、`every_original_receipt_is_read` は元の where seed と同じ実装の実在から逆方向を構成する。原判定の元 ordinal ごとの一意性を使って、読み手の値と同じ receipt と示した。
2. `Frame580` は任意の元 receipt と**一意に書かれた** root role から、元 registry・head の bare binder・literal where の byte ID と child role を保って `AuthoredBodyFrame393` を作る。元 capture から出力なしの pending child を一つ出し、同じ request に `OriginalRequest502` の証拠を与える。これは visible な親候補の frame であって、選出結果ではない。実際の二つの rival では親 ordinal 2 と4、宣言ID 22 と25、where ID 269 と439 が残り、子 request が等しくても親をまとめない。method role が二つなら正確な lexical receipt は残るが、旧 root は none。
3. `Authors580` / `CompleteOffer580` は元 enum と where 引数を同じ point に結び、raw/author ordinal 1 で同じ行を得る。実 seed では元 author 全列の `(raw,author,left)` は `[(0,0,42),(1,1,43),(2,2,37)]`。実 enum は singleton の人工的な列だけでなく、元列全体で `FirstIs 43`。同じ元列を使って式の普通の `Read` と、旧 `recoverOldStamps478` の全列の位置再現を示した。enum の raw 1 と再帰 RHS の author 2 を組み合わせては受理しない。動的な compiler gate はこの位置検査に含まれない。
4. `StaticGate580` はこの actual surface で登録された head が全て constructor application であることと、C577 exact static bundle（未分類、declared と同じ snapshot）・空の modes では旧 compiler が**任意の実可視 head 位置で**成功できないことを示す。実 seed で可視 0／head 0 の元 seed 宣言、point 43、四つの正しい GD1 CheckedTable 行、元 frame と普通の enum 入力は同時にあるが、旧 OriginalHead / PrecheckedHead / AuthoredInputEvent561 はない。候補や表を空にしたためではない。
5. `LegacyGate580.checked_nullary_head_at_the_same_address_iff_typed_metadata` は、実位置、点 capture、用意済み宣言を固定して、旧 compiler が同じ場所で `.nominal k []` を返す必要十分条件を明示した。登録された key/name と arity 0、primitive 解釈なし、旧 invariantNominal flag が条件。**その flag をこの周に補ってはいない**。旧 compiler の希望の結果を出所の証拠として使わない。

## 残りと次

- 次は C577 を変えず、書かれた enum owner と標準 list 型付けに由来する独立な typed snapshot の命題を先に固定する候補がある。§4.5 の enum、§4.6 の nominal、§6.3–6.4 の literal where / list variance を分ける。旧 flag は実際の意味への橋を証明してから使う。一般の C561 source-stage 被覆、StageCorrespondence・ledger は未完。
- 再帰の頭や等号を片方向の bound から導かない。§10.21 の独立な正則求解接続、実候補の選出、S4、K2、最終 NoFalseRejection はいずれも未完。signed lane、unused や端点のユーザー判断は変更していない。
- [固定目標の証明設計](../design/dots-cycle-580-close-physical-nominal-where.md)、[実入力と旧 gate の分離](../design/dots-cycle-580-pending-child-and-physical-offer.md)。

## 検証・公開

- 08:30 UTC の枠。実開始 08:32:51.738860 UTC、封緘時点の経過 50.13 分。前回完了 `ac2015612f02f48cb2eae55f3eafaf2a617d6f62`、統合 `dafc59e8f459012345123c374858ff30c7712323`、常設 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、inbox `e0da31f94adb0cde3de7a2c04d7695322f89a893`（I-113、終了時も ACTIVE）。
- 公式 Lean 4.35.0（eb6cafb7290e8bd5f2937522d8d804f58f02bafc）。同じ統合 pin の C579 検証済み依存閉包 4,727 件と C579 の公開後再生済み 7 モジュールを再利用。C580 の新規 9 モジュール／独立 Audit 3 本は公開 Git blob とバイト一致の別根に取得し直し、`lean -j 1 --trust=0 -DwarningAsError=true`、すべて exit 0。34 項目は標準公理のみ。Rust の新検証はせず、同一 pin の C572 パーサ結果以外は主張しない。全体 Lake build / verify-lean.sh は standing orders により未実施。
- Audit SHA-256: 固定目標 `9d46434c0411021c6e68fc27412dc10833ce4ab014535626e2bed4c8624b262c` (13)、enum/旧 gate `6c9d137605fb8661f1a5af15ae3655dae8cc396bc7d1c4e172da6e4f4a92a0cd` (14)、author 全列 `26942d4b6aa0028f76bc7290ad564efed02ab60a8d8c3bae6682399536c2cfae` (7)。
- 途中版 `099c2dfa9f27e209fadf2751976ae2ad93cb98ba`、`ff6c7620813d29eb5b2911c66c71dbf86f0a2d92`、`91488522d1c721dd48e20925f672c942f96ca9d6`。work/dots-main のみ。合計18差分パス（以下15パス、報告1、心拍2）、既存 Lean は集約の import 9 行追記だけ、C579 の固定目標は完全に同一。他ブランチ、仕様、Rust には書いていない。使用量は不明。

- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereComplete580.lean` `b93261a1d039019fafa92cfff40e554549ae60cb`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereFrame580.lean` `355cc32062a905512e55e6cc5810196df0ccd513`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereActualFrames580.lean` `b2139d6a96e18758487cb51ed0cdb75118deebec`
- `lean/Audit/Cycle580I111CompleteNominalWhere.lean` `fb40122de0a35f112c753f876342420864eb4284`
- `notes/design/dots-cycle-580-close-physical-nominal-where.md` `876ed41aab293560aa84e52614d9cb29781c417b`
- `lean/Yulang.lean` `faa0806167413f1094276cf683a905668c77652e`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereAuthors580.lean` `c926be33ac5df1d58dbc9790ef739c597c4343a4`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereStaticGate580.lean` `0aa24d6b2728327a341e2064a8c4f18668507796`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereSeedReplay580.lean` `ff1a9b708a8b29a91f02ce3e3ac10bf3a72a9163`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereReadySeed580.lean` `a964c8dd3165c1d3da5fb30854f014b6ccb3b509`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereLegacyGate580.lean` `2ea70d856dd8ff185441c9e4e954dd5e699c9f19`
- `lean/Audit/Cycle580I111PhysicalEnumAndStaticGate.lean` `16b3b9dd7172c6883a1f695d1e49bdd1ddab1da8`
- `notes/design/dots-cycle-580-pending-child-and-physical-offer.md` `5c98ef5e570f4d8d29b2a07700bf5bab049a2784`
- `lean/Yulang/GeneralDeclarativeI65I74SurfaceS3NominalWhereCompleteOffer580.lean` `608d2401f3bbd047f0f9889f816b66366c67a55b`
- `lean/Audit/Cycle580I111FullOriginalAuthorOrder.lean` `491f41c49af9e76c253a91fae395d681a377f7b7`
