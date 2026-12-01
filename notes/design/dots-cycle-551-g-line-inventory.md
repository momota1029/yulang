# C551 / I-107: G 各行の閉鎖範囲、残る前提、仕様参照

この一覧は C443 の設計表を読み替えるもので、元ファイルは変更しない。「条件付きで閉じた」は、その行の固定命題を既存の名前つき入力に対して証明したという意味。全ソースから証拠を作り、宣言的に許される全プログラムを受理する `NoFalseRejection` や M1 全体を証明したという意味ではない。特に現行 [§6.5](../../spec/06-roles.md) は cast なので、G13・G14・G20 の比較や観測の典拠にしない。

## 共有供給と、表から読み取れない主張

- `SourceSupply522 := SourceSupply521 ∧ G08OriginalCatalogueProducer522`、`SourceSupply521 := SourceSupply507 ∧ G07OriginalSplitSourceProducer517`。末尾の二成分は局所の実例があっても全称で証明したとは数えない。
- `SourceSupply507` は元 occurrence の許可と出所 `SourceAuthority507`、局所判断を同じ元位置の decoder と結ぶ `SourceCertificates507`、旧適合モデルでの意味 `SourceModelSound507` の三部分を維持する。G06 の肯定的な不一致の発行は同じ元位置で native の可能性がない範囲。旧 `SourceSupply` の無制限版には C503 の反例がある。G04 の producer 前提 `G04Entry` と GD の全称の検査完全性を、渡された供給札から自動で得たとはしない。
- G20/G21 の `OldElectionBoundary` は、真の元の可視 ordinal と独立な旧 trace があることを既存選出が正確に検査する入力。`PositiveK2Boundary` は成功なら各適合モデルで unused を辿らない厳密な戻りがないとする入力で、既存ソース全部についての K2 同値でも、モデルごとの道か共通の道かの決定でもない。局所 leaf 比較はそれぞれ `G20OrdinarySupply` / `G21SlotSupply` から受ける。
- 節番号は現行 [型](../../spec/04-types.md)、[role・method・cast](../../spec/06-roles.md)、[推論核](../../spec/10-inference-core.md) に対応。行の出典は各周の手渡し報告と、I-85・I-88・I-101〜107 の判断。

| 行 | 固定範囲と実証明 | 渡したままの主な前提 | 範囲外と行先 | 現行節 |
| --- | --- | --- | --- | --- |
| G00（参考） | [C447](../handoff/dots-cycle-447.md) • `selected_wire_iff_exact_local_report447`・`check_full_sound447`、I-82 の元選択の有限局所範囲 | 元の単一選択・報告と観測範囲 | 全可視候補は G01/G10、where は G03/G15 | §6.2–6.4、§10.14.2 |
| G01 | [C448](../handoff/dots-cycle-448.md) • `exact_call_site_choice_iff_whole_wire448`・`Opaque448.Whole.check_full_sound448` | 解決済み visibility/load、bare nominal の元呼出し | parser/import 自体の完全実装は対象行なし。構造候補・混在元引数 G10/G20/G21、where G15 | §4.6、§6.2/6.4、§10.14.2–4 |
| G02 | [C449](../handoff/dots-cycle-449.md) • `exact_frame_wire_iff_independent_report449`・`ListSites449.Frame.check_full_sound449` | 実宣言の invariant list-binder head、検査された実サイト | 見ていない payload の K2 を全 graph の rank で排除しない。where G03/G15、相変化 G03b | §4.7b、§6.3 |
| G03 | [C454](../handoff/dots-cycle-454.md) • `exact_same_phase_report_iff_finite_wire454`・`check_full_sound454`、I-85 の同相 | 実親と順序つき literal where、同一 raw graph 上の同 role・raw Alias、元の出力なし | author/capture 由来の相変化は G03b。任意構造と typed 出力は G15/G16 | §6.3 |
| G03b | **未閉鎖**。I-85、[C454](../handoff/dots-cycle-454.md) の別行 | 併合を認可する元の author/capture 等式と実相遷移 | 新しい実 raw graph を再読して K2 を証明する汎用接続なし。G15–19 は受け渡し、G19 は既知クラス内のみ | §6.3、§10.14.1–2 |
| G04 | **未閉鎖**。[C479](../handoff/dots-cycle-479.md) の `Producer479.G04Producer` と [C485](../handoff/dots-cycle-485.md) の `Producer479.G04Entry` | GD 済み単一実可視候補、独立な `basis.ExactFor`、同相元入力・issuer の producer | 全候補 G05/G10、合流後の全 payload G08、GD は独立に下行。元 typed projection と actual issuer の一般接続はこの行の未証明 | §4.3/4.7b、§6.3、§10.5.3 |
| G05 | 条件付き [C492](../handoff/dots-cycle-492.md) • `fixed_g05_goal_holds_with_the_original_demand_scoped_dispatcher492` | `G05ExactVisitInputs487`、`G05ExactLocalProtocol487`、`modelSound`、元の許可 | 一般 source からの完全な供給は新たな結論でない。三値の完全 report G10、既存診断 G09、保留の由来 G17 | §6.2–6.4、§10.14 |
| G06 | 条件付き [C500](../handoff/dots-cycle-500.md) • `fixed_g06_goal_holds_with_the_original_concrete_dispatcher500` | `G06FrameInputExact498`、`G06SupportExact498`、`G06ConflictInputExact498`。C507 の供給は native 不能の guard 付き | guard を外した肯定的衝突発行は含まない（C503/I-103）。tail scope G07、独立完成の欠如 G17 | §4.3、§6.3、§10.25/10.27/10.28 |
| G07 | 条件付き [C521](../handoff/dots-cycle-521.md) • `the_frozen_G07_is_closed_conditional_on_the_new_supply521`、`G07Goal515` | `SourceSupply521` の `G07OriginalSplitSourceProducer517`。同じ元木の書込み後だけ全モデル意味 | 書込み前で型を決める旧 C509 目標は反例あり。任意 mask/隠れた field 勝手な復活は含まない。射影 G14、実構造 where G15 | §4.3、§6.3、§10.25/10.27/10.29 |
| G08 | 条件付き [C522](../handoff/dots-cycle-522.md) • `fixed_G08_closes_with_the_original_SourceSupply521_premise522` | `SourceSupply521`、独立に与える元の frame/局所 catalogue と元の B6 | `G08OriginalCatalogueProducer522` は共有供給へ。承認済みでない native 全般は未供給、宣言比較の局所側 G20 | §4.7b、§6.3 |
| G09 | 条件付き [C523](../handoff/dots-cycle-523.md) • `fixed_G09_goal_holds_for_the_original_supplied_stable_scope523` | `SourceSupply522`、完備した安定 roster、実候補と signed gate | 兄弟全体の安定化は未閉鎖。G16 は供給された手渡し、G19 はすでに安定な一覧を使う | §6.2–6.4、§10.14 |
| G10 | 条件付き [C524](../handoff/dots-cycle-524.md) • `fixed_G10_goal_for_complete_original_source_marks524` | `SourceSupply522` と独立な元三値印、実全席 signed gate・元 ordinal・一意選出 | 全 mixed/native/構造候補の印の生成は未閉鎖。G20/G21 は元入力の局所検査で全候補生産器ではない | §6.2–6.4、§10.14.1–4 |
| G11 | 条件付き [C525](../handoff/dots-cycle-525.md) • `fixed_G11_goal_for_all_original_typed_explicit_outputs525` | `SourceSupply522`、実選出済み typed frame、元 B6 | 既定値 G12、親・兄弟への授受 G16、完全な表層からの元 frame・signed 生成は未閉鎖 | §6.1/6.3、§10.5.3 |
| G12 | 条件付き [C526](../handoff/dots-cycle-526.md) • `fixed_G12_goal_for_original_default_and_explicit_outputs526` | `SourceSupply522`、識別済み元 typed frame と元の位置・B6 規則 | 反復中心 G13、元選出の全体生成は G10 の残り。同名の明示だけが既定値に勝つ | §6.1/6.3、§10.7 |
| G13 | 条件付き [C527](../handoff/dots-cycle-527.md) • `fixed_G13_goal_for_the_original_elected_variable_head527` | `SourceSupply522`、G10 実選出、等 arity の変数列 head | 複合 head 内の一般の反復未閉鎖。G20 は宣言比較であり一般の出現等式ではない | §4.7b、§6.2/6.3 |
| G14 | 条件付き [C528](../handoff/dots-cycle-528.md) • `fixed_G14_goal_for_original_endpoint_observations528` | 元 G10 勝者、出所のある端点、元 typed projection | 端点に出所がない optional-only、任意 mask は含まない。G07 の exact 元残部は任意 mask を供給しない | §4.3、§6.3、§10.25/10.27–29 |
| G15 | 条件付き [C529](../handoff/dots-cycle-529.md) • `fixed_G15_goal_for_original_structural_where_and_separate_support529` | `SourceSupply522`、同じ selected source、実 clause 森と独立な support | 任意の自動 source 再構成なし。typed 手渡し G16、完了 release G18、相変化 G03b | §6.3、§10.5.3/10.14.2 |
| G16 | 条件付き [C530](../handoff/dots-cycle-530.md) • `fixed_G16_goal_for_exact_original_associated_handoffs530` | `SourceSupply522`、独立に成立する有限 typed route、元の既存親・兄弟位置 | 新しい兄弟や任意 route の生成なし。current port G18、安定化 G09 の残り、相変化 G03b | §6.1/6.3、§10.5.3 |
| G17 | 条件付き [C531](../handoff/dots-cycle-531.md) • `fixed_G17_goal_with_original_receipts_and_guard531` | `SourceSupply522`、元 ordinal 付きの有限 provenance、一前提の経路 | 多前提について同周の finite ground 補題はあるが、固定 G17 や全 compiler には未接続。実完了と許可は G18 | §6.3、§10.8.2/10.14 |
| G18 | 条件付き [C532](../handoff/dots-cycle-532.md) • `local_G18_scope_with_canonical_original_write_and_existing_current_port532 : G18Goal532` | `SourceSupply522`、同じ元の有限完了 producer、元 write ordinal、current signed port と exact catalogue | 現行許可を一般に生産しない。新 raw graph の生成は G03b、単なる保持は release ではない | §6.3、§10.14、I-79 |
| G19 | 条件付き [C533](../handoff/dots-cycle-533.md) • `fixed_G19_on_the_original_class_and_the_independent_old_roster533` | 同じ元入力クラス、G09 の安定元一覧、実出力名・位置と既存ルート | 動的に新しいクラスを作る G03b は未閉鎖。K2 が先、実候補の曖昧さが出力矛盾より先 | §6.2–6.4 |
| G20 | 条件付き [C551](../handoff/dots-cycle-551.md) • `fixed_G20_goal_for_all_original_declared_windows551 : G20Goal`。C550 の固定範囲、任意有限証拠木と全元窓 | `SourceSupply522`、`OldElectionBoundary`、`PositiveK2Boundary`、`G20OrdinarySupply` | C534 の legacy invariant 外側は declared に読み替えない。全 K2 と任意 compiler での窓・葉の供給は別 | §4.7b、§6.2–6.4 |
| G21 | 条件付き [C551](../handoff/dots-cycle-551.md) • `fixed_G21_goal_for_all_original_declared_inputs551 : G21Goal`。C550 の固定範囲、全実 kind 位置と元窓 | `SourceSupply522`、`OldElectionBoundary`、`PositiveK2Boundary`、`G21SlotSupply` | 元 source の任意 compound lowering、完全な signed 供給、rank-2 lowering、全 K2 は別。旧選出の証明を同一局所位置から捏造しない | §4.2/4.6/4.7b、§6.2/6.3、§10.3/10.9.6 |
| GD | **未閉鎖**。[C462](../handoff/dots-cycle-462.md) の `actual_shell_readiness_failure_iff_finite_bad_capture` と [C463](../handoff/dots-cycle-463.md) の `prepareTable` は部分 | 実有限 shell、外部で検査健全性が与えられた証明書 | 各 `DeclarationReady` を検出するデータだけの検査の全称完全性は未証明。G04 は既に検査済みの宣言を一度だけ読む | §6.2/6.3、I-88 |

**統合の境界。** ここでの定理・残件の所在は `work/dots-main` の読み戻しで確認した。監督枝への取り込みはこの一覧の主張でない。新しい意味論の選択は行わない。
