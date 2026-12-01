# Cycle 522 · I-106 で固定 G08 を証明し、G09 の安定した曖昧診断に接続

道具: モデル名は不明、Lean 4.35.0・GitHub アプリ; 委譲: なし（Yulang 枠）。使用量の枠: 不明。

## I-106: C521 の元の G08Goal を条件つきで閉じた

開始時は I-105 の pin `4dbb309232f7f022375d8bdc3aaddddfdd25859e`。初読周の数え方を保守的に取り、G08 の資料供給案を名前つきで保存し、G09 の目標を先に固定した。作業中に I-106 を発見した。統合先との差分は inbox の追記一件のみで、常設指示・Lean pin・作業先端は同一だった。I-106 に読み直してから、次の Lean 定理を先に検証・公開した。I-106 の正規の期限は C523 の報告まで。

`fixed_G08_closes_with_the_original_SourceSupply521_premise522 : G08Goal`

固定した定義 `G08Goal` と `SourceSupply521` は一字も変えていない。通常群の有限検査の健全性・完全性、承認済み unary covariant native 群の健全性・完全性、両群の旧モデルでの意味、元の body/where/B6 とその適用後の全適合モデルの二節を、C521 の八証明から合成した。元のソース台帳、native 観測、選択済みフレームと型付き body/where の各仮定はそのまま。主型性の主張ではない。

初回段階で定義した `G08OriginalCatalogueProducer522` は「一つの需要と台帳に対し、独立に正当化されたすべての対象報告に使える有限の元資料カタログを供給する」という別の運用上の命題であり、固定 G08 の定理に追加の前提として使っていない。カタログの普遍生成は未証明。C521 の混在例で二つの実 packet が同じ元の where/B6 を読み戻し、片方を抜けば失敗し、実際に postfit があることを確認した。元の G07 は引き続き元の供給の前提つき。

## G09: 元候補全体・安定相・実際の K2 を分けた scoped な検査

固定 `G09Goal : Prop` は実候補テープと安定相が供給済みの範囲に限る。今回はその数値の検査器と exact 契約を証明し、固定命題そのものと、兄弟の一般安定化は証明しない。

- **健全性・完全性**: `stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522` は安定したファイル末尾、raw が安全、元 ordinal 全順序の signed gate が安全、保留なし、異なる実宣言 ID 2 件以上、元順の重複を除いた ID 一覧、正確な ambiguous tree/verdict、書込みなしを iff で読む。元の位置から資料のない候補を補わない。独立に与えた全候補の入力、G05 signed 根と実訪問の契約は置き換えない。
- **候補の正確さ**: 実際に使った typed tape 内のどこに肯定証拠があったかを `OriginalHitInG09Tape522` で持つ。一覧のすべての ID に元 raw/visible の実位置があり、実際の一致を全部一度だけ報告する。違う ID は違う元 ordinal である。順を変えれば一覧の並びは変わるが、同じ一致集合・両側の元の safe gate の下では曖昧の結論は同じ。一つの元宣言の import を何回繰り返しても二候補にはならない。
- **モデル**: 受理した全 ID の実入力の意味が、同じ一つの旧適合モデルの中で同時に成立。ordinary source head、旧 whole/plain、C521 の新しい mixed input を分けて適用。候補の B6 は照合に不要で、仮の書込み後モデルを求めない。旧 guarded 選択は同じ exact tape に対して新しい曖昧と共存しない。
- **互換性**: 元の C417 X6 の独立した二候補と安全性が与えられれば、同じ scoped 曖昧診断になる。旧入口の返答や優先順位は変えない。signed が失敗したときに旧検査へ自動で逃がす道は作っていない。

- **signed の意味**: 実 receipt と許可の law があれば、独立な候補評価の全原 ordinal は signed 側と同じで、安全の必要十分条件が各元候補の承認済み訪問に戻りがないこと。偽の allSafe ビットを仮定せず、元の走査が安全なときの曖昧 report を source から再取得する。

- **group の負証拠との分離**: 同じ元フレームの完全な group は、plain／native とも同じ引数で「裸の application」の剛体不一致や保留にはならない（構文だけの結論）。旧適合モデルがあれば、同じ候補・引数の guarded 衝突とも共存しない。

## 本物の検査例

1. 異種三候補（同じ tag の三 binder 合流、確定した ground、単一 binder）で、無加工の signed receipt は元 raw 0,1,2 をすべて走査し、元 ID 57,58,59 を曖昧として受理。元順を逆にして同じ結論、書込み先を 80 から 81 に替えても同じ結論。登録順の古い一覧、重複 ID、欠けた候補、短い signed receipt、暫定相は拒む。
2. 三候補について元の B6 annotation も実際に組み立てた。ターゲットが str の同一旧モデルでは、ground の一件だけが仮に書けば str に合い、残り二件は空 record を書くので合わない。それでも選ばず曖昧であり、互換な一件の literal write を報告へ注入しても拒む。
3. 実際に保留中の別候補を含む非一点の入力では、signed 走査は安全で、二つの変数候補は実際に一致していても最終曖昧を出さない。別の実例では全三候補が元の head に一致し raw root は安全だが、元候補 0 の実子訪問が再帰を返すので、signed K2 を曖昧性より優先する。
4. C521 の通常 + 真正な非一点 native が混在する一宣言で、B6 annotation を一件も供給しない実状態でも、元の二つの数値入力は順序どおり一致する。逆順・引数不足では一致せず、元の本体の reader は B6 が無いため失敗する。これは診断の入力と出力の分離であり、この単一候補を曖昧と呼んでいない。

5. 別の元 role が先頭を占める scalar 例: 本物の int の ground と二つの plain 形が一致。可視 ID 57,58,59 に対し signed の元 raw は 1,2,3 のまま。raw 0 の別 role は診断に現れず、最初の元 ordinal を見かけの 0 に差し替えると拒む。scalar を空 record として観測する偽の sign は入れていない。

spec §6.2 の具体化地点での可視性、§6.3 の合流後の捕捉・書込み・兄弟安定性と C443 G09 の行を照合した。旧 Yulang2 の監査（work/dots-audit 55574b60、notes/audit/x-oracle.md の X5/X6）では同型の構造 variant head が parser/lowering で止まるため、旧実機で新しい三候補が通ったとは主張しない。質問ノート、削除、Rust/CI、性能計測なし。

次: 実際の兄弟反復から、同じ original occurrence の安定した相と完全な候補生成を結ぶ。今回の固定目標の証拠をその補助に使うが、動的な安定化、任意の native/ordinary 候補供給、全 solver の完全性は閉じていない。

## 確認した主な宣言の索引

- residual: `G08OriginalCatalogueProducer522`、`SourceSupply522`、`the_extended_original_supply_preserves_both_frozen_prior_layers522`、`the_extended_original_supply_provides_the_named_unproved_g08_catalogue_boundary522`
- goal: `G09Goal`、`ExactG09Ambiguity522`
- local: `the_new_supply_layer_still_implies_the_original_conditional_g07_goal522`、`the_named_catalogue_coverage_is_nonempty_on_the_actual_mixed_where_and_b6_report522`、`missing_independent_lower_does_not_become_an_authorized_catalogue_item522`、`the_entire_ordinal_tape_is_exact_in_the_only_admissible_safety_lane522`、`stable_ambiguity_acceptance_is_exact_for_the_frozen_local_G09_judgment522`、`stable_ambiguity_blocks_a_provisional_an_unread_required_return_or_pending_cell522`、`a_stable_G09_report_cannot_contain_an_output_or_update_even_after_two_actual_matches522`
- closure: `fixed_G08_closes_with_the_original_SourceSupply521_premise522`
- source: `canonical_g09_diagnostic_keeps_each_original_declaration_id_at_most_once522`、`distinct_two_ids_are_exactly_the_threshold_for_nonduplicated_ambiguity522`、`every_id_in_the_original_tapes_match_list_is_a_real_match_evidence_at_an_actual_slot522`、`two_distinct_real_implementation_ids_underlie_any_accepted_stable_report522`、`any_number_of_copies_of_one_original_declaration_is_never_ambiguity522`、`independently_read_original_assessments_replay_the_same_whole_candidate_list_in_order522`、`an_accepted_original_g09_tape_used_each_actual_slot_without_filling_any_missing_assessment522`、`the_signed_g09_entry_is_equivalent_to_complete_original_assessments_and_exact_stable_report522`、`g09_never_overrides_an_independently_authorized_actual_required_k2_return522`、`an_ambiguous_diagnostic_does_not_materialize_any_associated_output_or_where_write522`
- triplet: `every_positive_assessment_has_its_original_input_meaning_in_every_single_old_model522`、`all_claimed_distinct_candidates_fit_the_same_old_model_without_requiring_any_postwrite_model522`、`all_three_original_heads_use_one_real_source_model_even_with_an_associated_output_request522`、`all_three_heterogeneous_candidates_are_actual_distinct_hits_at_original_slots522`、`the_actual_signed_receipt_scans_all_three_original_source_slots_before_ambiguity522`、`actual_three_way_ambiguity_survives_the_reverse_original_order_and_output_target_change522`、`duplicate_import_names_an_old_slot_list_or_an_unread_candidate_cannot_be_a_stable_diagnostic522`、`an_actual_three_way_ambiguity_is_not_a_provisional_error_or_a_selected_output522`、`three_real_candidate_bodies_compute_their_different_actual_output_types_at_the_same_target522`、`even_the_only_body_that_would_fit_the_expected_output_cannot_win_the_three_way_choice522`、`even_the_literal_compatible_ground_output_is_rejected_as_a_write_on_an_ambiguity_report522`
- priority: `a_bare_original_input_can_match_without_the_missing_constructor_attestation522`、`two_real_matches_do_not_hide_an_actually_pending_third_candidate_on_a_safe_signed_tape522`、`returning_bare_proof522`、`returning_inspecting_proof522`、`a_genuine_required_child_return_wins_over_all_three_original_positive_assessments522`
- compat: `after_a_stable_source_scope_the_canonical_report_is_accepted_exactly_when_real_ids_differ522`、`stable_ambiguity_as_a_verdict_does_not_depend_on_the_order_of_real_candidate_ids522`、`old_guarded_tape_keeps_its_waiting_exact_ordinals_and_matching_ids_when_read_by_g09522`、`an_exact_ambiguity_of_the_same_old_guarded_scope_cannot_coexist_with_a_unique_selection522`、`a_real_raw_root_cycle_cannot_be_overridden_by_any_stable_ambiguity_packet522`、`the_old_exact_x6_two_head_diagnostic_has_the_same_scoped_g09_result522`、`an_original_g09_hit_has_its_own_raw_slot_and_stored_positive_assessment522`、`the_collected_ids_are_exactly_the_hits_reached_in_the_same_original_tape522`、`the_stable_report_includes_every_actual_matching_identity_once_and_only_actual_matching_identities522`
- grouped: `a_finite_grouped_input_reads_the_exact_original_frame_and_every_written_report522`、`every_independent_grouped_candidate_has_finite_input_packets_without_any_B6_witness522`、`a_real_mixed_nonpoint_input_enters_the_candidate_tape_without_reading_a_B6_output522`、`no_output_annotation_was_needed_to_keep_the_only_authored_positive_input_id522`
- signed: `the_verified_signed_ambiguity_gate_is_safe_iff_no_actual_candidate_has_an_authorized_return522`、`independent_stable_signed_source_evidence_suffices_for_the_unmodified_g09_ambiguity_report522`、`g09ScalarGroundHead522`、`actual_int_ground_and_two_distinct_plain_shapes_can_be_stably_ambiguous_without_a_fake_scalar_sign522`、`the_actual_scalar_g09_case_has_a_real_old_fitting_model522`、`an_off_role_raw_declaration_does_not_appear_in_the_diagnostic_or_compress_the_authored_ordinals522`

- separation: `the_same_grouped_candidate_cannot_be_a_bare_rigid_miss_or_a_bare_waiting_application522`、`no_guarded_negative_is_supported_at_the_same_actual_grouped_candidate_in_any_old_fit522`

旧 X6 回帰: 統合 pin と同じ blob 2165a03ba9a160f42fa8e106a8d79a654eba2a4d の Audit/Cycle417I74X6AmbiguousSpec.lean を、依存三ファイルも元 blob と一致させて厳格に再実行。終了 0、12 件の公理照会は標準公理のみ。既存コードに変更なし。

## 公開と機械検証

- 実開始 21:30:00 UTC、報告封印 2026-11-29T22:20:20.173Z。固定 integration/m1-final "ae2aa3d64d3acc662ac07ba802a46395e0327e5c"、開始作業枝 "1c1adb20f009c06bd8319415342615ebbc3ac817"。常設指示 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、封印時 I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 旧 G07、残件、G08 目標および新旧の供給前提の実 blob を読み戻し、順に d634582d5954faf69236e14b1df1ea2c2b2734c2 / bb65031226c7ce828ce6f0661d3f906717d4c229 / 7034ea952def2994e6c97639f32f627636ff5171 / 7961d9bbbef8d467da8f0ff471fdddde4be1551a / a2264a66994637572e2fc202bf7e10b6664c808c / 7290f710f2416ae508f0dd10cb15f3147ffb13a8 / 40ad7672fde7acdb63bd439b01b3bb107559b89e / 09a2a77ca5222d9047827e37fc359080b7359d05 / b9c029c94b1adfef4f858f8f1354e9c0aae0a6de / eedd6bb54e3995e38f4d3fdedc344741083fbf95 が一致。凍結 Audit と README、および spec は差分なし。
- 封印前 c3f96c7423f899d08d835a78a7da1ae9d874be47 の正確な差分は 36 パス。新 Lean 本体 22、新監査 11、既存は umbrella の import 追記と heartbeat のみ。小分けを含むすべての新規ファイル、コードと監査の canonical Git blob を読み戻した。
- Lean 4.35.0。各公開 source と一致する別作業木で lean --trust=0 -DwarningAsError=true を使用、各組・集約は終了 0。専用監査の lake build --wfail 終了 0、12 jobs。公理照会 61 件は標準公理の範囲内。全体の Lake と tools/verify-lean.sh は常設の制限どおり未実行。
- 公開組（固定 commit / 公理数）:
  - residual: ff477af6a56a66f093efc2654b7214a1dd5bc87f / 4
  - goal: 6c77b6bc66744ff532d25c8dd545da7b27776da8 / 2
  - local: ec97d29d7e65101de71133c0a49ee159471d2514 / 7
  - closure: 0bdda335a4464d0e401da48afcd498393dafb58a / 1
  - source: 22ef229e2beddbd7d077117dc71477f41d9c5341 / 10
  - triplet: a7334a89946d16da8f0b3360ec178443e3deb7e6 / 11
  - priority: 703ed544dfc003014265faabd91173e1c6d0cabd / 5
  - compat: a2fe9a4b2df4ba26d9a491343a67be9f16e70ea6 / 9
  - grouped: 5f765c271c9c6e07bb916b379728931397d106d8 / 4
  - signed: 3bd5acf50d09dbad70861c9e77a48b66ba6371f4 / 6
  - separation: 78a52e6f490b33816f956fa96b36a55058e7d96c / 2

### 公開した新規ファイル

- lean/Yulang/GeneralDeclarativeI65I74G08OriginalCatalogueResidual522.lean
- lean/Yulang/GeneralDeclarativeI65I74SourceSupply522.lean
- lean/Audit/Cycle522G08NamedResidual.lean
- notes/design/dots-cycle-522-g08-supply-and-g09-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G09StableGoal522.lean
- lean/Audit/Cycle522G09FrozenGoal.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FiniteCatalogueFixture522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09ExactDiagnostic522.lean
- lean/Audit/Cycle522G08SupplyAndG09ExactReport.lean
- lean/Yulang/GeneralDeclarativeI65I74G08FrozenGoalProof522.lean
- lean/Audit/Cycle522I106FrozenG08Goal.lean
- lean/Yulang/GeneralDeclarativeI65I74G09OriginalIdentity522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09OriginalSourceTape522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09SignedAmbiguity522.lean
- lean/Audit/Cycle522G09IdentityAndSignedSource.lean
- lean/Yulang/GeneralDeclarativeI65I74G09AllCandidateModel522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09ThreeSourceFixture522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09OutputPressure522.lean
- lean/Audit/Cycle522G09ThreeRealCandidates.lean
- lean/Yulang/GeneralDeclarativeI65I74G09ActualPendingThree522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09ActualSignedReturn522.lean
- lean/Audit/Cycle522G09ActualNegativePriority.lean
- lean/Yulang/GeneralDeclarativeI65I74G09StabilityAndOldGate522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09OldX6Compatibility522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09OriginalOccurrence522.lean
- lean/Audit/Cycle522G09OriginalCompatibility.lean
- lean/Yulang/GeneralDeclarativeI65I74G09FiniteGroupedInput522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09MixedInputsWithoutB6522.lean
- lean/Audit/Cycle522G09GroupedInputs.lean
- lean/Yulang/GeneralDeclarativeI65I74G09IndependentSignedContract522.lean
- lean/Yulang/GeneralDeclarativeI65I74G09ScalarGroundFixture522.lean
- lean/Audit/Cycle522G09IndependentSignedAndScalar.lean
- lean/Yulang/GeneralDeclarativeI65I74G09GroupedSourceSeparation522.lean
- lean/Audit/Cycle522G09GroupedSeparation.lean
