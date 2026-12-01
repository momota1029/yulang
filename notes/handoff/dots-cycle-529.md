# C529: G15 の元の構造 where と支持を分離

C443 G15 と spec §6.3 の有限範囲について、不変の G10 選出から後に、
元の宣言の where 節と実子を組み立てる固定目標を証明した。
対象は同じ旧 State の元フレームに対応する、独立の有限な診断森・支持森を
実際に持つ場合。新しい候補選択、原始ルール全体の供給、G16 の兄弟書込や release は主張しない。

- `fixed_G15_goal_for_original_structural_where_and_separate_support529`：
  元の有限列の任意の節について、宣言・節 ordinal、literal Clause 全体、元要求の
  occurrence、実際の lexical capture または compound placement で構成した引数、
  元の出力先をその場所で照合する。検査器が通るのは同じ実診断森・節列のときに限る。
  `every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529`
  は数字だけではなく、その位置での本物の有限子導出を返す。
- 同じ要求が支持側にも現れる場合であっても、支持の順番を診断順序にしない。
  支持先は別に元の順で読み、選出完了、元の型付き出力 receipt、支持側が raw K2
  でないことを検査する。root raw K2 と通常の署名つき独立 K2 の優先は変えない。
- 節が零件の場合も、追加した外側のレポートは元 root occurrence、role、
  実宣言 ordinal、選出された元候補の位置を確認する。
- 新しいレポートを、実 C431 の既存単一子の木および C509 の実選出・実子とも照合。
  既存 G12 が生成した正の where 森を、実元候補と型付き子を保って新しい診断森へ
  運べる。G12 の正の供給から新たな support を作らず、任意の原始規則全域が
  完成したとは言わない。
- 一つの実宣言の record、variant、変数の三つの節を kernel で確認した。
  構成した要求の role と引数が等しく診断子も全て同じでも、元の節が入れ替われば
  不合格になる。偽出現・置換した節・診断子の順序・支持木を診断子へ足す試験も不合格。

次の候補は、新しい指示を先に読み、G15 の同じ source trace が持つ完了根拠を
G16 の許された親・兄弟位置へ受け渡す局所境界を固定すること。
今回、意味論の新しい判断を要する点は加えず、質問ノートはない。削除なし。利用枠の残量は不明。

### 追加の境界

- 実 child が raw K2 なら、親の診断木にはその物理 where 位置の rejected として
  現れるが、同じ要求の完了を support に使うことはできない。
  `an_actual_raw_K2_where_child_is_rejected_at_its_diagnostic_slot_and_cannot_produce_support529`。
- 実宣言・物理 root/宣言位置・各節の lexical demand がすべて同じなら、
  他の State の変更や同じ診断森の別の支持証明だけでは G15 の報告は変わらない。
- 役割と要求 payload だけを比べる弱い実装は、同じ payload・同じ診断子を持つ
  異なる元 where 節の交換を受け入れてしまう。実際の source 条件を使う G15
  検査器は同じ具体例を拒否する。旧 G12 署名つき実行が成功した場合の
  G15 側への親子・証拠の移送も kernel で確認した。

## 監査対象の宣言名

上の主張に対応する、固定 G14 射影・実原典位置・保持条件・検査例の公理監査一覧。

### GeneralI65G15ActualSource529.lean

- `every_written_clause_keeps_its_same_instantiated_lexical_request529`
- `ordered_actual_where_forest_has_one_diagnostic_tree_for_each_literal_child529`
- `exact_selected_report_preserves_every_original_clause_and_child529`
- `a_support_producer_does_not_occupy_a_literal_child_slot529`
- `fixed_G15_goal_for_original_structural_where_and_separate_support529`
- `where_forest_at_actual_request_and_tree529`
- `every_original_clause_has_its_independent_diagnostic_derivation_at_the_same_ordinal529`
- `two_actual_clause_ordinals_cannot_be_the_same_child_occurrence529`

### GeneralI65G15OriginalEligibility529.lean

- `actual_G15_report_read_reflects_the_same_G10_seat_and_actual_where_catalogue529`
- `raw_root_K2_prevents_G15_synthesis_before_looking_at_any_child_or_support529`
- `replacing_support_without_changing_the_same_diagnostic_forest_does_not_change_report529`
- `existing_actual_C431_singleton_recovers_the_identical_source_tree529`
- `signed_G15_uses_original_G10_selection_then_source_at_that_exact_physical_seat529`
- `actual_independent_signed_open_return_blocks_G15_before_reading_even_complete_support529`

### GeneralI65G15PositionsAndFixtures529.lean

- `independent_support_at_an_original_need_retains_the_producer_and_its_typed_output529`
- `G15_never_uses_support_order_as_diagnostic_order_even_when_a_producer_is_a_where_request529`
- `for_the_same_original_frame_only_exact_diagnostic_trees_determine_G15_report_identity529`
- `actual_lexical_binder_is_inherited_at_its_own_original_clause_and_argument529`
- `a_real_nonvariable_lexical_argument_retains_only_that_original_placement529`
- `the_checked_structural_where_envelope_includes_the_original_root_and_candidate_address529`
- `even_a_clause_free_report_must_match_the_original_root_and_raw_candidate_ordinal529`
- `Fixture.three_real_original_clauses_keep_lexical_intervals_and_distinct_child_occurrences529`
- `Fixture.actual_emission_rejects_swapped_equal_role_clauses_wrong_position_and_an_extra_diagnostic529`
- `Fixture.genuinely_distinct_original_structural_clauses_can_instantiate_the_same_role_and_payload529`
- `Fixture.swapping_same_payload_clauses_is_rejected_even_with_identical_diagnostic_children529`

### GeneralI65G15PriorActualWhere529.lean

- `old_positive_original_selection_supplies_exactly_an_empty_support_lane529`
- `old_actual_dictionary_tree_replays_as_same_G15_diagnostic_tree_without_new_support529`
- `the_existing_G12_compiler_produces_an_exact_original_diagnostic_forest_for_G15_529`
- `Fixture.a_real_compound_selected_source_and_its_existing_scoped_child_reappear_exactly529`
- `Fixture.the_original_legacy_certificate_has_one_real_child_not_an_inserted_producer529`

### GeneralI65G15SignedActualWhere529.lean

- `the_old_signed_G12_emission_provides_the_same_real_where_forest_for_G15_529`
- `Fixture.actual_signed_compilation_supplies_an_original_G15_where_forest_with_the_same_parent_and_child529`

### GeneralI65G15AdversarialSourceBoundaries529.lean

- `an_actual_raw_K2_where_child_is_rejected_at_its_diagnostic_slot_and_cannot_produce_support529`
- `G15_literal_emission_depends_only_on_original_address_and_the_actual_clause_demands529`
- `same_original_lexical_diagnoses_are_invariant_under_unrelated_state_changes529`
- `Fixture.a_payload_only_comparison_has_a_concrete_false_positive_that_the_original_G15_checker_rejects529`

## 検証と公開

- 実開始 2026-11-30T04:34:52.791Z、封印を準備した時刻 2026-11-30T05:25:13.602Z。固定 integration/m1-final ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時の作業枝 63e24faffb19ef8f16b91764ca930fabc0cc7751。standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 心拍: 10: 9061015ec4c153c11db2366e84378ddf7cc5c02f / 20: 9ad43c3c0448f9c027f752cebf1c80ff3d81f0a4 / 30: 7381e5ad6b598af6a4244159d4557f62c5a84fd6 / 40: 14d5dd7d8914ec88b3a5bbbef72d7b27f60af6fd / 50: 4906ed600e2dfe9abf4202cd8a51307689d5d6f1。
- 34 件の保護 blob（旧供給・固定目標／G11–G15、Audit、README、Lake 定義、指示ファイル、spec）の一致を照合した。封印直前 4906ed600e2dfe9abf4202cd8a51307689d5d6f1 の差分は 28 パス。既存ファイルの変更は umbrella の import 追記と心拍のみ。新規 Lean 本体 19、新監査 6。各ファイルは公開後に元の内容を読み戻した。
- Lean 4.35.0：canonical tree と同じ Git blob を別作業木で lean --trust=0 -DwarningAsError=true で再確認し、全組と集約は終了 0。専用監査の lake build --wfail 終了 0（7 jobs）。新モジュールの公理照会 36 件は標準公理の範囲内。全体 Lake・tools/verify-lean.sh・旧 Yulang2 実機は未実行。
- 旧 C431 original structural where の監査を元 Git blob のまま再実行（2 ファイル、20 公理照会、すべて終了 0）: Cycle431I74StructuralWhereLegacyEndpoint c34420ff93107320bb4c4ee99e3c1330e6ad4dac / Cycle431I74StructuralWhereSpec 5572c5e0d287d356dd2305da1a8a70f3a64db5ab。

### 中間公開

- literal-where-wire: d31ad885fbd63e3bbcfc13dfe2ff5b8dade46081
- fixed-g15-actual-source-trace: 7e18520a6e3f8b13e92ed4391187dcf52ae371c1
- original-election-and-legacy-c431: 53418c76a09cea32766326dfe18c1e0cacf18d78
- diagnostic-support-and-exact-address-tests: d76f555e4a934c5864602dd33400aff6756c632f
- existing-typed-child-forest-bridge: 8610a78e183f4d1a6ec612c9e6a169089d862b7d
- signed-existing-where-end-to-end: 7893bd1a177370eedf421b14b28771b3f9ee4d20
- raw-child-and-weak-comparison-boundaries: c34631870dc9d6f89926db7238d70af4f80ddc35

### 追加したパス

- lean/Yulang/GeneralDeclarativeI65I74G15WhereWire529.lean
- notes/design/dots-cycle-529-g15-original-where-order.md
- lean/Yulang/GeneralDeclarativeI65I74G15Goal529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15ExactSource529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15WhereAt529.lean
- lean/Audit/GeneralI65G15ActualSource529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15AfterElection529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15C431Boundary529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15SignedPreflight529.lean
- lean/Audit/GeneralI65G15OriginalEligibility529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15SupportSeparation529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15LexicalPositions529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15RootAddress529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15ActualClauseFixture529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15SameDemandFixture529.lean
- lean/Audit/GeneralI65G15PositionsAndFixtures529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15ExistingSelectedForest529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15RealTypedForestFixture529.lean
- lean/Audit/GeneralI65G15PriorActualWhere529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15ExistingSignedForest529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15SignedForestFixture529.lean
- lean/Audit/GeneralI65G15SignedActualWhere529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15RawChildSeparation529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15SourceNoninterference529.lean
- lean/Yulang/GeneralDeclarativeI65I74G15WeakPayloadBoundary529.lean
- lean/Audit/GeneralI65G15AdversarialSourceBoundaries529.lean
