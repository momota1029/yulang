# cycle 490: G05 の K2、再生不成立、続行の境界

## I-100 / G05Goal

- 任意の元問題・元需要・独立な許可、prefix の整合、実根の座標と guard、各候補の元引数開始を含む `G05ExactVisitInputs487` の下では、遅延 router が `.blockedByK2 hits` を返すことと、元の先行検査が同じ `hits` を返すことが同値。完全報告を供給しても別の K2 経路は増えない。陽性列は非空で重複のない元登録順。どの ordinal も独立に訪問された実循環に対応し、各陽性について元の `p.state` の全適合モデルに通る同じ有限 constructor return がある。局所照合器、報告の供給関数、後段を選ばない。
- 同じ exact scope で `.notReplayed` となるのは、実 K2 がなく、その呼出しで供給された完全報告と有限証拠の組が検証に通らないとき、かつそのときに限る。「その証拠がない／読めない」と「局所不一致」「言語の K2 拒否」を区別した。他の証拠まで存在しないとは言わない。
- `G05OrderedSafeChoices490` は、元の全可視候補が非再帰で、各候補の元 index・ordinal・宣言で独立に認められた局所判定を一つずつ並べた条件。`G05ExactVisitInputs487` と `G05ExactLocalProtocol487` の下で、供給関数について存在量化した続行値の集合は、この条件を満たす列に同じ後段を適用して得る値の集合と一致する。どの判定列も厳密報告と検証できる有限証拠にできる。実装が常に証拠を自動供給するとは言わない。
- 全候補に既に一つ許された続行列があり、後段が列そのものを返すとき、続行列の一意性は、元の実 roster の各候補で独立な局所意味が一価であることと同値。ある元候補で別の二判定が許されるなら、他の全候補を同じに保ったまま、別々に受理される二列を作れる。仕様上の一価性や辞書選択は新たに決めていない。
- 局所 token の変換は、元 index・ordinal・宣言と読み取った判定を保つと証明した呼出し側の写像を使う。元の根・候補 tape をそのままにし、局所 token のみを交換。前の wire がある報告を受理した場合、正しい変換後は任意の報告に対する受理 Bool が全部同じで、同じ後段なら遅延 router の結果も全件同じ。固定 wire の受理クラスは元候補順、元 ordinal、局所区分、各訪問キーの所属、priority が同じこと。訪問リスト内の順・重複は表記差であり、キー欠落や元行の入替えは許さない。二段変換と合成一段変換は同じ wire を返す。

固定の三節と証明の対応は [命題の照合](../design/dots-cycle-490-g05-clause-map.md)。旧入口の Bool と crossed tags、exact report から全適合モデルの証拠への条件、任意 report の有限証拠化には C488 の定理を引き継ぐ。C490 で固定 `G05Goal` を結合した定理は宣言していない。C492 の期限は維持。G04 に戻らず、実局所型付けから独立 prior を作ること、局所意味・照合器の一般実装、辞書合成はしていない。新規設計質問なし。

## 実入力の対照

- 実 source の三可視候補と他役割一つ。二つの rigid match の手前で、元候補の真の K2 は `[1]`。局所 token が古く報告が検証できなくても先に拒否する。同じ循環位置があるが実訪問を許していない入力では、同じ不完全証拠は拒否ではなく再生不成立。
- 同じ exact scope と独立な局所判定の下で、二つの token 形式を実行。新形式に古い token は通らず、元根・tape を一切変えずに移すと同じ報告が通る。判定を変える不正な変換は元報告には通らない。実候補の一つに意図的に二値を許した fixture では、不一致の列と未解決の列が別々に続行する。
- 非公開の追加試験では、真の K2 を含む固定 wire を移行しても、その候補の局所 token は `none` のまま。元報告と訪問キーの重複は通り、キー欠落、偽の priority、行順変更、候補の欠落は移行前後とも通らない。arity 0 の実 fixture と三形式の連続移行、実一候補だけを変える完全報告の再生と固定 wire の全ルート観測も個別に厳格検査。非公開の試験 source は Audit から import しない。

## 削除

権威の 10,732 Lean source を新規に取得した SHA と照合して再集計。I-100 の 18 入口はすべて通常 production と個別 Audit の直接 import を持つ。例えば `WhereSamePhase454` の `InternalReport` / `exactReport` は `WhereSamePhaseSource454` が使う。`FlatDispatch481` からの旧 raw-grouped 入口も実際に呼ばれる。実際に外せる未参照対象は 0。既存ファイル・宣言の削除 0、import の移し替え 0。`Audit.lean` と README は凍結のまま。C486 の削除を再計上しない。

## 追加した Lean ファイルと公開定理

命題と試験の意味は上の節。ここでは追跡できるよう名前をまとめる。

- `lean/Audit/Cycle490I74G05BoundaryProofs.lean`（個別の公理監査）
- `lean/Audit/Cycle490I74G05ExactOutcomesActual.lean`（10 件）: `actual_three_candidate_original_demand_has_an_exact_visit_scope490`, `the_same_original_demand_with_no_prior_has_an_exact_visit_scope490`, `each_version_of_the_fixture_token_codec_realizes_the_same_independent_rule490`, `same_ordered_g05_continuation_replays_with_fresh_tokens_but_stale_tokens_do_not_replay490`, `genuine_k2_preempts_stale_tokens_but_the_same_input_without_that_visit_does_not_replay490`, `two_genuinely_permitted_local_choices_reach_distinct_ordered_continuations_not_a_default490`, `checked_finite_fixture_replays_identically_after_only_local_token_replacement490`, `the_actual_fixture_instantiates_the_token_only_transport_theorem490`, `explicit_fixture_token_map_is_lawful_between_every_two_versions490`, `explicit_fixture_token_map_computes_fresh_receipts_without_rebuilding_the_source_wire490`.
- `lean/Audit/Cycle490I74G05LocalReceiptProofs.lean`（個別の公理監査）
- `lean/Audit/Cycle490I74G05WireClassProofs.lean`（個別の公理監査）
- `lean/Yulang/GeneralDeclarativeI65I74G05ChoiceReification490.lean`（2 件）: `every_exact_g05_safe_choice_reifies_a_full_wire_and_reaches_its_own_ordered_continuation490`, `all_observable_successful_g05_continuations_transfer_between_exact_local_protocols490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05ContinuationReflection490.lean`（2 件）: `every_independent_eligible_g05_report_reflects_exact_ordered_original_local_choices490`, `attainable_g05_continuation_values_are_exactly_the_independent_ordered_original_choices490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05ExactOutcomePartition490.lean`（3 件）: `a_deferred_g05_route_rejects_some_k2_iff_some_original_slot_really_recurs490`, `exact_deferred_g05_nonreplay_iff_no_actual_k2_and_no_accepted_supplied_report490`, `an_exact_g05_deferred_route_with_some_source_cycle_is_independent_of_any_local_implementation490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05LocalChoiceDeterminacy490.lean`（3 件）: `an_allowed_g05_choice_at_one_original_slot_can_replace_only_that_slot490`, `duplicate_allowed_verdicts_at_one_original_g05_slot_have_distinct_exact_replayable_mark_lists490`, `g05_attainable_ordered_mark_list_is_unique_iff_local_meaning_is_single_valued_at_original_slots490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05OrderedSafeChoices490.lean`（2 件）: `g05_priority_keeps_every_ordered_original_local_choice490`, `every_independently_permitted_g05_safe_choice_list_has_an_exact_report490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05ReceiptComposition490.lean`（3 件）: `lawful_g05_token_maps_compose_without_changing_original_verdicts490`, `one_composed_g05_receipt_map_is_identical_to_two_sequential_token_list_migrations490`, `one_composed_g05_witness_migration_has_exactly_the_same_wire_as_two_sequential_migrations490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05ReceiptOnlyReportReplay490.lean`（5 件）: `a_scoped_g05_report_reencodes_only_local_tokens_preserving_original_roots_and_tape490`, `a_zero_argument_g05_report_reencodes_only_local_tokens_preserving_original_roots_and_tape490`, `a_lawful_computable_g05_token_map_preserves_accepted_reports_for_any_actual_arity490`, `a_usable_g05_token_map_outputs_an_accepted_wire_with_exactly_the_same_roots_and_candidate_tape490`, `the_accepted_g05_report_rechecks_after_only_local_tokens_change_for_any_actual_arity490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05RefusalBoundary490.lean`（2 件）: `exact_deferred_g05_refusal_iff_original_preflight_refusal490`, `exact_deferred_g05_refusal_has_all_and_only_original_hits_with_same_fit_returns490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05TokenMap490.lean`（4 件）: `two_exact_local_protocols_cover_all_decoded_g05_verdicts490`, `chosen_g05_token_map_is_lawful_when_the_target_codec_covers_the_source490`, `a_checked_g05_ordered_assembly_is_preserved_by_a_lawful_computable_token_map490`, `any_successful_g05_row_assembly_can_reencode_only_its_local_token_list490`.
- `lean/Yulang/GeneralDeclarativeI65I74G05WireAcceptanceClass490.lean`（5 件）: `g05_report_row_equivalence_is_symmetric490`, `g05_report_row_equivalence_is_transitive490`, `for_one_accepted_g05_wire_every_other_report_accepts_iff_it_is_the_same_exact_report_class490`, `a_lawful_g05_receipt_translation_preserves_the_acceptance_bool_of_all_report_serializations490`, `g05_token_only_translation_preserves_every_deferred_outcome_with_that_wire490`.
- 既存 Lean ファイルは `lean/Yulang.lean` への import 10 行の追記だけ。`lean/Audit.lean`、README、旧入口、固定 G05Goal は同じ。

## 検証・公開

Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。Yulang の委譲なし。モデル・使用量は不明。

- 公開の固定 commit から 10 production、4 Audit を取り直し、全 14 の Git blob SHA とローカルバイトを照合した。別の焦点 overlay で `lean --trust=0 -DwarningAsError=true -o <対象.olean> <対象.lean>` を段階 A/B/C に分けて実行、全て exit 0。個別 41 定理の `#print axioms` は `propext`・`Classical.choice`・`Quot.sound` の部分集合のみ（依存なし 1 件を含む）。新規 Audit は別の Audit を import しない。
- 対象に絞った `lake --no-cache build --wfail Audit.Cycle490I74G05BoundaryProofs`、`… Audit.Cycle490I74G05LocalReceiptProofs Audit.Cycle490I74G05ExactOutcomesActual`、`… Audit.Cycle490I74G05WireClassProofs` は 2/3/2 jobs、各 exit 0。C481、C487、C488、C489 の旧個別 Audit 8 ソースも、前周の固定 Git blob を取り直した上で四組の焦点厳格 Lean（exit 0/0/0/0）。
- 今回および旧回帰対象の import 閉包は、既公開の正確な範囲からリポジトリ source 4647 件の SHA を検査。欠落と未解決 import は 0。依存の SHA 検査は全依存のビルドではない。禁止構成なし。全体 Lake build、`tools/verify-lean.sh`、実機は実行していない。全体検証は監督役の範囲。

公開バイトの厳格検証ログ SHA256: A `604efcaf9e1f73cd2e9fbfb0958d53f84ff6d536fb3f0bd90ede22faa69ebec2`、B `fda5edd91978e3a53750e7ca8a1aa611b19e694aa8bfefd7d95c47981824af89`、C `76a4ddc9dde47da8d378f70450493159b47f39204a5bc456fede36179a8e4423`。依存 SHA 一覧: `11362ce70384a8eec814cece5197775309fe4b1653e30b52da32fdb153d6b1a3`。

`work/dots-main` のみ。`integration/m1-final` の `dc51fb0613f5df358f1ff4cc86a39dff22981a8b`（常設指示 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-100 inbox `5dbffec4b4d8b9b6664230cb5f7773b9b9d71301`）、前周の完了心拍と固定報告から復元。予定起点 `2026-11-28T13:30:00.000Z`、確認後の初回心拍時刻 `2026-11-28T13:35:17.682Z`。

心拍・中間公開: 開始 `2445a4c01aafbb45428c1391ec1f383d6db21cae`、+10 `36c89dd91cea2e01909d45918f8827a667f6a755`、+20 `f760a617dec9039fd2b632e72f4157ef85c68eb1`（Lean `f2d732a764879affcaac3b520660726041f05afa`）、+30 `52a8c92406d50798c77472ce5c4898fb32bfd853`（Lean `6888fa26989377bd032c84745dddde85af58fb7c`）、+40 `e2c653cc661494350a94e2dafeb403b65188d2e9`（Lean `6026298046ada463c7866d4be95a32248d36d968`）。+40 時点で前周最終との差分 18 パス、追加 16、追記された集約 import と心拍のみ変更。既存ファイル削除なし。最終はこれに報告を 1 ファイル加え、完了心拍を更新するだけ。

凍結対象を固定読み戻しで再確認: `GeneralDeclarativeI65I74G05Goal487.lean` `f55081ccf832b142f39f69b4766910548e8f4626`、`GeneralDeclarativeI65I74G04Entry485.lean` `4d64aef638d0c54b039f27f90a5bc193a667fe3a`、`GeneralDeclarativeI65I74FlatDispatch481.lean` `d573dd1a7a5a8e4593009fb83ab86a3831b0b06e`。既存 Audit 集約、README と inbox も前周最終と同じ。

+45 再取得 (`2026-11-28T14:15:01.048Z` UTC) でも権威・inbox・作業先端・検証済み Lean tree が一致。報告時刻 `2026-11-28T14:20:00.001Z` UTC、予定起点から 50 分（初回心拍から約 45 分）。公開後の照合とチャット報告も 55 分以内に行う。
