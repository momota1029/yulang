# C550: I-107 の G21・G20 を固定し、元の位置と宣言変性に戻す

**G21Goal / G20Goal は本周で `Prop` として固定した。どちらの目標全体も証明または公理化していない。** 目標の blob は初回公開で確定し、その後は局所補題・対照だけを追加。C443 と仕様 §4.6・§4.7b・§6.2・§10.9.6（G21）、§4.7b・§6.2–6.4（G20）を参照。G20 の旧参照 §6.5 は今の cast 節なので依拠しない。I-107 を正式に取り込んだのはこの周の開始時の二親 merge。作業先は private `work/dots-main` のみ。統合側と仕様は変更なし。既存 Lean の変更は集約 import の追記のみ。削除なし。

## G21: 元の多引数の実 kind 位置

- 固定 `G21Goal` は、実可視候補と元の選択証跡、同じ元の引数番号に結びつく下端・上端の物理位置、宣言側の実 kind・位置・出所、および rigid/compound の局所証拠を要求する。普通の非名義 sibling に名義窓を要求しない。旧選出と局所の lowering は別の名前つき前提なので、新しい選出規則にはしていない。
- C535 の順序付き kind 表と直接の Int/Bool、C536 の同じ物理席・引数番号から全 flat roster を再生する結果は、元の位置を読む側に対応する。C536 では roster がそろっても raw の判断は別であり、旧選出は独立に完全な signed 証拠がある場合だけ再利用できる。C537 の型付き閉表の元行・種別の検査は位置読みの部品だが、unused を含む全子の商は判定には使わない。C538 の閉じた点の宣言比較は K2 前提を決める根拠の一部で、旧 Fits から typed row carrier の意味を引き出さない。C539–549 の自由行・効果 capture・一般の値検査は、この固定目標の任意の実宣言 slot/候補選出を直接閉じないので追加していない。
- 四つの物理 ordinal から読んだ元の入力は一意。四種の元の宣言役割と全ての物理位置に対する局所 checker を既存 reader と独立な判断の iff として確認した。本物の Int と、原 state に明記された row 順序 fact を一緒に使う実例には実際に適合モデルがある。別候補、誤った書き名、型/行位置を交換した証拠、元の行 fact を抜いた場合はこの証拠を通さない。任意の compound lowering、一般の元選出の供給は残る。

## G20: 任意有限深さ、宣言変性と inherited invariant

- 固定範囲は元の端点と実宣言の ordered mode。継承した invariant と本来の宣言 mode を区別し、必要な方向と crossing の全てを、任意有限深さの明示証拠木で照合する。有限の証拠木の意味を同じ元の全適合モデルに解釈し、足りる fuel があれば相互再帰の局所 checker が正確に通ることを示した。これは source 自体から必要証拠木を生成する定理ではない。
- C534 の実報告と実在する適合モデルを取り直した。元の中間窓の declared covariant と内側 contravariant が、継承 invariant のもとで全 crossing を通す。crossing 一つの脱落、宣言 mode の入れ替え、元の fact の差し替えを実際に拒む。元の外側 key21 は旧 `.invariant` メタデータで、新しい固定 declared 範囲を満たすと偽らない。C534 の旧 report は受理のまま。外側まで橋を作る場合はこの区別を残す。

## I-107 の K2 境界と次

- 一つの槽の等値は宣言変性の双方向比較。unused に厳密な子辺を付けず、等値だけの歩行と真の構造段を含む戻り道を区別した。名義子が全て unused の範囲では、元の実引数の表記とは無関係にモデルごとの strict return はない。普通の葉への浅い構造手順についても、追加の source 辺を与えない名義 graph なら同じ。raw 全体の K2 や、モデルごとの道か全モデル共通の道かは決めていない。
- 次の周では固定目標を変えず、まず元の全窓の列を局所検査と合わせる。全ての元入力から旧選出・任意の compound lowering・実 K2 の前提を供給する問題は、この条件つき checker の証明とは別に数える。期限を延ばさない。I-107 は C549 終端に初見、C550 が最初の実着手なので、保守的に次の C551 を区切りの目安とする。全体が閉じなければ目標ごとに残件を一つずつ命名し、同じ周に G01–G21/G03b/GD の前提と範囲外、現行節参照を一覧にする。C443 本体は編集しない。新しい質問なし。

## 検証と反映

- 実開始 2026-12-01T01:33:51.318Z。integration a3a04e04b967f3c8b9f319b1ffaf65b70b0b296a、開始時 work 58a6707251490b8e1ba920e5e8759f70589cf29c、I-107 5e07982b36bc3d7b887b0d7505b96219144da7a9、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4。work の二親 merge 5660225768c63111423620812006aa4a116e9164 は統合 inbox の blob のみを取り込み。C549 の前周公開ファイル 76 パスを開始 SHA で照合。
- 心拍（経過分と commit）: 0 edf54194439315c26f5c2fe2635834d32075ca04 / 10 4c0bf7429362ce904f60f242c1319fb4b386f373 / 20 f7ce0304373cd50506de1de62bab7323978e3772 / 30 d1c162a8ab4d53c633e518bfe9253ed4bfc9adf9 / 40 58565e70cf742bfa0cd09d81c21486d25da5ef71 / 50 ec1058a6c1a13c5023157ad767c514419f38dfda。
- 19 Lean モジュール、19 専用監査、45 問合せ。公開前の個別 Lean 4.35.0 --trust=0 / warnings-as-errors は標準公理のみ。公開済みソース・監査の byte と Git blob を再照合し、外部直接 import 9 件を開始基準で固定。
- 公開から再取得したファイルのみの独立出力先での再生成は 124。元の重複場所の端点を含む focused Lake --wfail は 124、有限コード側の focused Lake は 124。全追加監査を一つの Lean 入力に集めた試行は not-run。対象を絞った再取得監査は not-run（0 のみ完了）。別に、再取得した各 source を個別検証時の source と byte 照合してから、その個別 object を使い同じ全監査を一つに集めた結果は 124（独立した再生成とは別）。全体 Lake・verify-lean.sh・CI・Rust/Yulang2 実機は未実行。使用量不明。
- C443 と spec 04/06/10: 1c7918d059f316446055a747a26759b7500b043a / 2574477aae4173d0e3e9fdc3057278ce97c18eed / 2732b1d76476e382489803943a9f44fa18aef544 / 60008e0edd66649f48d9ab387d7892b6037138d0。既存の C534/535 の実 fixture を元 source から照合し、実機動作を創作していない。
- 既存 direct import は開始時の GitHub work を参照。局所にある source は既存の Git blob と照合。既存 transitive import には前周までの object cache を再利用。

### 中間公開

- freeze-i107-goals-for-mixed-positions-and-nested-comparisons: f02a49ea4ddefbce2646b4737a8101d429161d01
- prove-unused-path-exclusion-and-the-two-local-soundness-bridges: 17afbcad94c0a6fdc1fc557774e03fec342a2259
- verify-g21-full-local-input-and-g20-exact-crossing-tree-in-a-real-subwindow: e0417ad5edbaffdf7c3a06b312b7552a867b5396
- verify-real-rigid-scalar-and-row-positions-and-arbitrary-finite-comparison-availability: 016b68f62d3fb82da4eca11740a036d5480c96f3
- show-declared-comparison-preserves-shallow-native-structure-with-no-extra-edges: 6fff0c810eeb79c5072d5ac41793dc45839b5535

### ファイル

- lean/Yulang/GeneralDeclarativeI65I74I107DeclaredK2Boundary550.lean
- lean/Audit/Cycle550I107DeclaredK2Boundary.lean
- lean/Yulang/GeneralDeclarativeI65I74I107OriginalCallBoundary550.lean
- lean/Audit/Cycle550I107OriginalCallBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G21Goal550.lean
- lean/Audit/Cycle550G21Goal.lean
- lean/Yulang/GeneralDeclarativeI65I74G20Goal550.lean
- lean/Audit/Cycle550G20Goal.lean
- notes/design/dots-cycle-550-i107-fixed-goals.md
- lean/Yulang.lean
- lean/Yulang/GeneralDeclarativeI65I74I107UnusedPath550.lean
- lean/Audit/Cycle550I107UnusedPath.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ProofTreeSound550.lean
- lean/Audit/Cycle550G20ProofTreeSound.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ReadCompleteness550.lean
- lean/Audit/Cycle550G21ReadCompleteness.lean
- lean/Yulang/GeneralDeclarativeI65I74G21CheckLocalPosition550.lean
- lean/Audit/Cycle550G21CheckLocalPosition.lean
- lean/Yulang/GeneralDeclarativeI65I74G21CheckWholeInput550.lean
- lean/Audit/Cycle550G21CheckWholeInput.lean
- lean/Yulang/GeneralDeclarativeI65I74G20FiniteTreeChecker550.lean
- lean/Audit/Cycle550G20FiniteTreeChecker.lean
- lean/Yulang/GeneralDeclarativeI65I74G20CheckerSound550.lean
- lean/Audit/Cycle550G20CheckerSound.lean
- lean/Yulang/GeneralDeclarativeI65I74G20OriginalFacts550.lean
- lean/Audit/Cycle550G20OriginalFacts.lean
- lean/Yulang/GeneralDeclarativeI65I74G20ActualThreeLevelCertificate550.lean
- lean/Audit/Cycle550G20ActualThreeLevelCertificate.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TypedLeafSupply550.lean
- lean/Audit/Cycle550G21TypedLeafSupply.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OriginalRowSlot550.lean
- lean/Audit/Cycle550G21OriginalRowSlot.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ActualTypedMixedSource550.lean
- lean/Audit/Cycle550G21ActualTypedMixedSource.lean
- lean/Yulang/GeneralDeclarativeI65I74G20FiniteTreeAvailability550.lean
- lean/Audit/Cycle550G20FiniteTreeAvailability.lean
- lean/Yulang/GeneralDeclarativeI65I74I107ShallowComparison550.lean
- lean/Audit/Cycle550I107ShallowComparison.lean
- lean/Yulang/GeneralDeclarativeI65I74I107ShallowNoReturn550.lean
- lean/Audit/Cycle550I107ShallowNoReturn.lean

### 個別公理監査の対象

- Yulang.I107FixedGoals550.DeclaredSame
- Yulang.I107FixedGoals550.DeclaredStrictReturn
- Yulang.I107FixedGoals550.OldOriginalSelected
- Yulang.I107FixedGoals550.PositiveK2Boundary
- Yulang.I107FixedGoals550.G21Goal
- Yulang.I107FixedGoals550.ActualLocalPosition21
- Yulang.I107FixedGoals550.G20Goal
- Yulang.I107FixedGoals550.ActualNestedWindow20
- Yulang.I107FixedGoals550.an_actual_native_child_requires_a_used_declared_value_position
- Yulang.I107FixedGoals550.declared_nominal_equality_does_not_move_to_a_different_constructor_or_ordinary_node
- Yulang.I107FixedGoals550.a_nominal_with_only_unused_parameters_can_take_no_strict_quotient_path
- Yulang.I107FixedGoals550.singleton_phantom_values_compare_both_ways_without_reading_their_written_arguments
- Yulang.I107FixedGoals550.the_phantom_argument_cannot_be_a_strict_return_in_the_declared_quotient
- Yulang.I107FixedGoals550.each_nested_comparison_tree_proves_its_exact_model_obligation
- Yulang.I107FixedGoals550.the_fixed_nested_window_judgment_has_the_exact_original_meaning_in_every_fitting_model
- Yulang.I107FixedGoals550.the_original_kind_receipt_is_unique_on_the_four_raw_ordinals
- Yulang.I107FixedGoals550.every_independent_original_kind_receipt_is_read_by_the_original_reader
- Yulang.I107FixedGoals550.local_payload_test_uses_only_the_written_pattern_and_the_two_actual_child_endpoints
- Yulang.I107FixedGoals550.a_position_certificate_is_exact_for_kind_formal_and_original_lowering
- Yulang.I107FixedGoals550.matching_declared_arity_uses_the_original_mode_table
- Yulang.I107FixedGoals550.a_checked_declared_application_has_all_its_actual_kind_and_payload_positions
- Yulang.I107FixedGoals550.one_actual_original_input_checks_its_full_mixed_position_boundary_exactly
- Yulang.I107FixedGoals550.inspectG20Tree
- Yulang.I107FixedGoals550.inspectG20Slots
- Yulang.I107FixedGoals550.a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode
- Yulang.I107FixedGoals550.a_checked_finite_tree_comparison_holds_in_every_model_of_the_same_original_state
- Yulang.I107FixedGoals550.an_explicit_ordinary_crossing_reads_its_exact_original_fact
- Yulang.I107FixedGoals550.an_explicit_original_fact_is_semantic_in_every_fitting_model
- Yulang.I107FixedGoals550.ThreeLevel.the_actual_three_level_source_checks_all_crossings_but_not_an_omission_or_fabrication
- Yulang.I107FixedGoals550.ThreeLevel.the_actual_original_three_level_report_and_new_comparison_refer_to_the_same_fitting_state
- Yulang.I107FixedGoals550.ThreeLevel.the_legacy_invariant_outer_c534_is_not_mislabeled_as_a_new_declared_scope
- Yulang.I107FixedGoals550.basic_unused_and_literal_slot_codes_are_exact_independent_of_the_other_positions
- Yulang.I107FixedGoals550.basic_slot_receipts_keep_real_literal_meaning_or_skip_only_declared_unused
- Yulang.I107FixedGoals550.covariant_row_wire_reads_the_written_binder_and_the_exact_original_row_fact
- Yulang.I107FixedGoals550.an_original_row_wire_is_sound_without_reinterpreting_a_value_at_the_same_number
- Yulang.I107FixedGoals550.MixedOriginal.the_original_mixed_source_with_its_explicit_row_fact_has_a_fitting_model
- Yulang.I107FixedGoals550.MixedOriginal.the_written_mixed_positions_accept_an_actual_row_and_rigid_scalar_but_not_other_candidate_or_source
- Yulang.I107FixedGoals550.MixedOriginal.checked_raw_positions_identify_the_same_original_roster_not_a_new_election
- Yulang.I107FixedGoals550.every_semantic_nested_comparison_certificate_passes_with_sufficient_finite_fuel
- Yulang.I107FixedGoals550.arbitrary_finite_tree_reading_is_exact_when_fuel_can_be_supplied
- Yulang.I107FixedGoals550.an_actual_declared_comparison_preserves_the_ordinary_versus_nominal_node_sort
- Yulang.I107FixedGoals550.compared_used_value_intervals_preserve_ordinary_shape_in_both_bounds
- Yulang.I107FixedGoals550.nominal_argument_comparison_reads_the_corresponding_actual_left_and_right_position
- Yulang.I107FixedGoals550.declared_equality_preserves_an_actual_nominal_whose_active_children_are_ordinary
- Yulang.I107FixedGoals550.a_shallow_nominal_cannot_return_through_its_declared_quotient_with_no_extra_edges
