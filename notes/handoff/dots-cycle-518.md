# Yulang C518 — G08 の全候補・元の where・関連型をつなぐ

**G08 は部分達成。G07 と G08 の閉じた行は 0。** 同じ tag に三つの plain binder を持つ実宣言で、合流後の値を全員に捕捉し、元の where で実子を一つ解決し、元の関連型出力先に合流値を結びつける一つの選択報告を、Lean の kernel で最後まで確認した。これは真に全候補が plain の枝。任意の候補や旧入口全体を置き換えない。未決、raw K2、候補の優先順位、言語の診断を変更しない。

## 何を証明したか

1. **同じ元本体に全引数を結ぶ（補助・健全性）。** どの元状態・完全な需要についても、同じ実宣言・物理 ordinal・元の三座標を照合し、元 ledger に支持された全引数の証拠が順番どおり揃った場合だけ本体へ渡す。引数の数・順や物理行を省かない。末尾の省略、引数の入替え、支持行の欠落、中心を固定した下端のすり替えを拒否した。全適合モデルにおいて、下・中・上の全モードで元の全合流値が各引数の型の意味である（`all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518`）。個々の腕を再配分しない。
2. **元候補列と従来の符号つき G05（相対健全性）。** `successful_G08_roster_reads_each_actual_candidate_without_substituting_a_diagnostic518` は、任意の候補リーダーが元候補列を読み切ったなら、実可視位置と実 raw 位置のひもづきを全候補で保つ。未読は不一致ではない。 `any_selected_g08_candidate_keeps_both_original_candidate_addresses_and_no_required_return518` は、元の候補権限と Bool が一致し、旧 G05 receipt の実検査に通った場合、必要な元 visit の符号が全て safe で、元列から肯定がちょうど一つのときだけ選ぶ。必要な signed cycle、raw K2、保留、位置の違いは選択を阻む。実 plain が二つなら選ばず、二行目を未読にした場合も選ばない。fixture の抽象 all-safe 入力は、当該 fixture で旧 receipt を生成したという主張ではない。
3. **元の関連型を、元の where と同じ宣言から読む（相対健全性・同値）。** 旧 B6 リーダーが名前を引く際に実際に使う `Identified` を抽出し、従来入力に対して旧リーダーと定義的に同じ結果を返す。元 B6 atlas、実節順、元 occurrence・宣言 ordinal・出力 index・literal target を保つ（`plain_body_rows_at_each_index_have_exact_original_occurrence_and_literal_target518`）。同じ名前と本体を別 occurrence に移すと読めない。異なる binder 二つ以上の plain 合流と実 where を持つ宣言については、任意のこの形の頭が旧 `DeclarationChecked.countsCovered` を満たせないことを証明した（`generic_plain_merges_with_where_cannot_be_forced_through_legacy_counts_coverage518`）。これは旧有限支援の不足で、言語の拒否ではない。実 nullary 子への安定した縮小は全置換で成立し、具体的な親は独立した `DeclarationReady` を満たす。
4. **明示 all-plain の最終選択報告（相対完全性・健全性）。** 許された入口を別にし、すべての可視セルを元 ledger から読み、その全引数で旧 `PatternK2` の必要箇所を検査する。raw に cycle がなく、全セルが実 whole-plain、可視列は一件、のときかつそのときに限って選択できる（`an_explicit_plain_root_is_elected_iff_raw_safety_and_a_single_whole_visible_candidate518`、ただし body 読取りの成功は別）。署名側も独立に成功した場合は同じセルを選ぶ。署名側で拒否されたものをこの入口で再試行しない。旧 child catalogue に対する相対 iff は `relative_full_plain_report_reifies_iff_the_elected_body_and_exact_where_report518`。出力の全モデル意味は、同じ書込み行を連言した **後** の全 FitsFull でのみ確定し、旧制約はすべて残る（`the_same_actual_plain_report_has_all_head_arguments_and_unchanged_output_targets_in_all_postfits518`）。
5. **具体例。** 親 81・実子 82、元の子は [710,0]。親の実出力は [710]、raw 0、出力 index 0、literal target 80。捕捉の三座標 (30,31,32) から B6 binder 101 が `str | variant 99 str` を読む。子を消す・子の実 slot を変える・型付き書込みを片腕 (40,40,40) に替えると全て false。target 80 を int とした適合モデルも適用前にはあるが、同じ実書込みの後は適合しない。元の合流値を持つ適合モデルは適用後にも残る。

6. **承認済み nominal は旧枝のまま元候補列につなぐ（相対健全性）。** `a_nominal_candidate_at_a_visible_slot_retains_the_independently_chosen_old_joined_event518` は、既に独立に読める `WrittenJoinEvent381` に限り、同じ完全な request、元宣言・raw 位置・可視位置で旧肯定証拠を候補列へ返す。試験は旧宣言 92、元 occurrence [191,3]、可視・raw 各 0 の実例。合流後の同一中心なら旧 positive、元の二腕の中心を別々に渡すか [191,4] に移すと供給なし。これを plain 規則で再分類せず、このセルを持つ列は明示 all-plain を通らない。既存 nominal receipt を同じ候補位置で使う補題であり、任意の nominal witness の実行生成・統合完了ではない。

7. **旧署名リーダーで再利用できない範囲を確定（補助、実装上の限界）。** `no_old_fixed_signed_receipt_attests_an_open_original_request_with_a_visible_candidate518`：元可視候補が非空で、元需要の任意の一引数の下・中・上が同一点でないなら、位置グラフ、許可、数値 receipt をどう与えても旧 `gateG05FixedReceipt491` は結果を返さない。旧 `PrecheckedHead` は三座標の一致が必須で、引数列の任意の位置にこの障害を持ち上げた。位置列を空にしても元要求を隠せない（旧 root 検査が排除）。実親 [710] の元入力 (10,11,12) についてもこの障害を kernel で確認した。これは旧リーダーの対応範囲であって、言語の拒否や新 checker の代替発動条件ではない。

## 仕様・旧実機との照合

spec `spec/06-roles.md` §6.3 と C443 G08 に従う。同一 tag の許可済み合流値は分割せず、raw K2、異種 nominal 不一致、入力順、子・書込みを置換しない。旧 Yulang2 の `work/dots-audit/notes/audit/x-oracle.md` の X5/X6 は、当該構造 variant head の parser/lowering が通らず、合流処理まで実機が届かなかったと記録している。従って今回の型付き Lean 例は spec との照合であって、Yulang2 実機の動作一致は主張しない。新たな意味論判断・質問ノートなし。モデル名と使用量枠は不明。

## 未確認と次の候補

- G08 の全体入口・全報告についての完全性は未証明。異種・未知の候補や sibling の安定化を新たに実装していない。次は混合（plain/nominal/候補待ち）の全ソース供給。既存の区間を勝手に一点に潰さず、非一点の元引数を受ける独立した符号つき visit 供給を一つ設計し、point の重なる部分で従来 receipt との一致を示す。書き込み付き nominal の報告も同じ上位入口へ接続する。既存 child catalogue を相対入力とし、任意の子の供給を得たとは主張しない。
- この全 plain 断片では安定した selection と旧 child replay の同値があるが、競合時の最終診断や主型性は主張しない。G07 の `G07OriginalSplitSourceProducer517` は未証明のまま。新しい前提を公理化していない。性能・Rust・全体 CI は行わず、凍結ファイルも触っていない。

## 公開と機械検証

- 実開始 17:31:10 UTC、報告封印 2026-11-29T18:22:38.262Z。固定 integration/m1-final "33ecb111b792c9ab5475830b2dfc203251e80f49"、開始作業枝 "92609bec8fa2259acea18e42d85878a5729ef7ba"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-104 inbox 78bf97602f835ac34aca0f40b4e9120c2263552d。封印直前に再取得し、変更なし。
- 旧 G07 / 新 G07 / 残件の実 blob を読み戻し、順に d634582d5954faf69236e14b1df1ea2c2b2734c2 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 6a06b81a1f32543147bfd6f62c3fd8c560c4d9f7 の正確な差分は 34 パス。新 Lean 本体 23、新監査 7、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、8 jobs。公理照会 81 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - frame: d23336c500e204bcd63b4e43c17e0e90fb2cdbd0 / 10
  - roster: 19915158669a1c01a5310d1204d9c41a78c7ac57 / 12
  - body: 04b159eabf775d67f8b8c7bd412c34ec0f99023e / 23
  - plain: 7cfc775b559a1666cc0cf9d6bc542d9a568952a9 / 21
  - boundary: 2ec3ba3a1a63ee1709b9ea5c6ed02acf73cf8b32 / 5
  - nominal: 9ee674656870a7c0f69420ad2c27f340c282001a / 5
  - point: d6dbaf71fcc3f9efab2a0e2937b8248498d566a0 / 5

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74G08AttachPlainFrame518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08WholePlainFrameHead518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08AttachedFrameFixture518.lean
- lean/Audit/Cycle518G08CompletePlainFrame.lean
- notes/design/dots-cycle-518-g08-election-and-literal-body.md
- lean/Yulang/GeneralDeclarativeI65I74G08OriginalRoster518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08UniqueFromOriginalGate518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08SignedGate518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OriginalRosterFixture518.lean
- lean/Audit/Cycle518G08OriginalSignedRoster.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OutputNames518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08LegacyWhereBoundary518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08LiteralBodyRead518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08LiteralWhereFixture518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ElectedPlainBody518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08AttachedHeadMeaning518.lean
- lean/Audit/Cycle518G08LiteralBody.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainOnlyStructuralGate518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainRootWhereReport518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainOnlyReport518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainOnlyPostfitReport518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainReportFixture518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08PlainPostwriteFixture518.lean
- lean/Audit/Cycle518G08PlainReport.lean
- notes/design/dots-cycle-518-g08-plain-report-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G08PlainElectionBoundary518.lean
- lean/Audit/Cycle518G08PlainElectionBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalSlot518.lean
- lean/Yulang/GeneralDeclarativeI65I74G08ApprovedNominalSlotFixture518.lean
- lean/Audit/Cycle518G08ApprovedNominalSlot.lean
- lean/Yulang/GeneralDeclarativeI65I74G08OldPointReceiptBoundary518.lean
- lean/Audit/Cycle518G08OldPointReceiptBoundary.lean
