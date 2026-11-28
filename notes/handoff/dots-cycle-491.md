# cycle 491: G05 の元候補 tape と局所証拠を別々に再生する

## I-100 / G05Goal

- `recheckG05FixedTape491` は、局所照合・報告・局所 token なしに、元需要の根、旧 root check、元候補ごとの全構造 packet を検査する。引数ゼロと非空の両方で、任意の報告と証拠の Bool は、この検査後に局所 token を読み報告を比較した Bool と同じ（既存 C488 dispatcher は変更なし）。構造の検査が失敗した固定 receipt は、どの局所 checker、token、報告を後付けしても受理されない。
- 同じ原問題・需要・独立 visit scope に対し、正しく読める二つの固定 receipt は同じ再検査済み候補計画と全符号を返す。どの固定 receipt が選ばれても、任意の独立な exact report は元の根と候補 tape を変えずに局所 token のみで完成でき、完成できる報告はちょうど exact report。元の座標と全 `FitsFull p.state` への局所証拠も、名前つき `G05ExactLocalProtocol487` とモデル証拠の仮定を満たせば保たれる。
- 任意の検証済み固定 receipt は、非空では旧 signed receipt と同じ gate を返し、引数ゼロでは K2 を出さない。正確な独立許可の下で陽性列は非空・重複なしの元登録順で、実訪問が循環へ達する候補だけを過不足なく含む。任意の陽性 ordinal には実元候補・元引数・許可済み経路と、同じ元 State の全適合モデルで通る有限 constructor return がある。任意の局所供給関数に対し、固定 receipt が検証できると、遅延 router の結果は旧自動先行検査と同じ。不正な固定 receipt 自体は `notReplayed` であり言語の拒否ではない。
- 成功した固定 receipt の各元 packet の path は、該当候補の**全順序付き訪問キー列**そのものを持つ。現在の許可で実訪問の集合が一件でも変われば、旧 receipt は新しい checker では構造段で不成立（K2 符号が同じ場合も）。逆に再コンパイル済み計画の順付きキー列が同じで、各元候補の計画キーで permit が一致するなら、計画外の許可変更は同じ raw receipt の再生や符号を変えない。受理済み完全報告から局所判定を忘れた gate と検証済み bare gate も一致する。
- 局所入力なしで旧元根と全候補 tape を作る `buildG05BareReceipt491` は、任意の `G05ExactVisitInputs487` で再検査可能な有限 receipt を実際に返す。呼出し側の emitter が独立な局所判定を網羅し同じ判定の証拠を返すとき、提出された任意の報告を `buildG05StagedWire491` が完成できることと報告が独立に exact であることが同値。生成結果は同じ根・候補 tape を保持し、旧入口で受理。実 K2 の場所に局所 token は生成せず、emitter は局所判定や候補を**選ばない**。

固定の節との対応は [二段証拠の照合](../design/dots-cycle-491-g05-stage-obligations.md)。この仕事は G05 の報告・有限証拠と実訪問の部分。固定命題 `G05Goal` を結合した定理は宣言していない。`G04Entry` に戻らず、compiler から独立な許可や局所意味を作ること、一般の照合器・辞書選択・新しい拒否仕様は対象外。観測キーの順・重複だけが異なる同値な報告からは、同じ emitter で出力有限 wire 自体も同じ。C492 の期限を変更しない。新規の設計質問なし。

## 実入力による対照

- 公開 Audit の引数ゼロ実 source では、他役割を飛ばした元 ordinal `[1,2]` の構造 packet が局所 token なしで正しく揃う。候補を省く、順序を逆にする、raw 元 slot を偽ると構造段で不成立。同じ正しい固定 tape に、不一致と未解決の二通りの独立 fixture 判定をそれぞれ対応 token で付けられる。古い token、供給なし、偽の元 slot は続行せず K2 も作らない。
- 非公開の追加対照では、非空需要で真の二件 `[1,3]` が元 registry の並べ替え後は `[0,3]`。候補 binder や別の元引数でしか起こり得ない循環は陽性にせず、実 K2 を持つ完全報告の token は `[none,some [12],none]`。不正な報告の陽性や不正 emitter は再生されない。
- 別の非循環の実 source で、許可前後の gate はともに `.allSafe [1,2,3]`。一件の実非循環訪問を許すと packet の path 数が `[0,0,0]` から `[1,0,0]` に変わり、古い固定 receipt は不成立。実訪問でない許可だけを変えた別の対照では、旧 receipt と符号を保持。引数ゼロの実行合成、非空需要で同じ tape に二つの報告・二つの rigid rival が残る対照も検証。元一候補の二つの実訪問を報告側で逆順にしても生成 wire は同一だが、raw tape 側の二経路を逆順にすると不成立。非公開の補助試験は新規 Audit の import にしていない。

## 削除の明細

最新権威から 10,732 Lean source の Git blob SHA を取り直し、元の 18 入口の直接 import を照合。18 全てが今も集約以外の通常 production と個別 Audit に読まれる。例: `WhereSamePhase454` を `WhereSamePhaseSource454` が `InternalReport` / `exactReport` に用い、旧 raw-grouped 入口は `FlatDispatch481` から直接呼ぶ。安全に外せる未参照対象 0。削除ファイル・宣言、移した import は各 0。凍結 `Audit.lean` / README は不変。C486 の受領済み削除は再計上しない。

## 追加した Lean ファイルと公開定理

上の節の主張と試験を、固定名で追えるようにする。

- `lean/Audit/Cycle491I74G05FixedRouteProofs.lean`（個別公理監査）
- `lean/Audit/Cycle491I74G05FixedTapeProofs.lean`（個別公理監査）
- `lean/Audit/Cycle491I74G05StagedProofs.lean`（個別公理監査）
- `lean/Audit/Cycle491I74G05ZeroFixedReceiptActual.lean`: `real_zero_demand_checks_all_authored_packets_before_any_local_token491`, `zero_demand_same_fixed_tape_completes_two_permitted_reports_but_not_missing_or_stale_local_data491`, `zero_fixture_original_visit_scope_is_exact_independently_of_local_variants491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05BareReceipt491.lean`: `compiled_fixed_g05_tape_has_exact_original_candidate_count491`, `fixed_g05_gate_agrees_with_existing_nonempty_signed_receipt_on_every_input491`, `every_exact_g05_scope_has_a_bare_checked_tape_even_without_any_local_classification491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05BareReceiptRoute491.lean`: `failed_fixed_g05_receipts_never_claim_k2_or_a_continuation491`, `a_checked_positive_g05_fixed_receipt_needs_no_full_report_or_local_tokens491`, `checked_fixed_g05_route_matches_automatic_preflight_and_full_replay_on_the_same_exact_input491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05CanonicalBareBuilder491.lean`: `a_built_g05_bare_receipt_replays_without_any_additional_input491`, `g05_bare_builder_succeeds_under_the_independent_original_visit_inputs_for_every_arity491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05FixedTapeExact491.lean`: `a_fixed_g05_tape_carries_exact_original_guarded_roots_full_roster_and_signed_recursions491`, `two_valid_fixed_g05_tapes_at_the_same_exact_scope_produce_the_same_checked_geometry491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05FixedTapeKeyBinding491.lean`: `checked_fixed_g05_packet_binds_the_complete_ordered_visit_keys_at_its_original_slot491`, `the_same_successful_g05_receipt_cannot_change_any_original_visit_list_between_permissions491`, `a_reusable_g05_receipt_certifies_the_same_independent_visit_set_at_every_original_candidate491`, `one_changed_actual_g05_visit_invalidates_a_previously_valid_fixed_receipt_even_before_local_replay491`, `fixed_g05_signed_bits_survive_an_off_plan_permission_change_with_the_same_ordered_plan491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05FixedTapePriority491.lean`: `an_exact_g05_report_priority_projects_to_its_very_same_signed_gate491`, `any_accepted_g05_full_report_has_the_same_bare_gate_as_any_valid_receipt_at_its_original_scope491`, `a_positive_g05_bare_gate_has_all_and_only_original_ordered_hits_with_same_fit_evidence491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05FixedTapeReader491.lean`: `erasing_g05_attached_tokens_keeps_exactly_the_fixed_receipt491`, `attaching_the_original_g05_tokens_reconstructs_the_original_wire491`, `fixed_g05_tape_read_is_exactly_root_check_compilation_and_original_tape_replay491`, `g05_full_report_reader_factors_over_read_only_fixed_receipt_for_both_actual_arities491`, `existing_g05_tag_equals_two_layer_fixed_tape_replay_on_every_wire_and_report491`, `failed_g05_fixed_receipt_cannot_be_repaired_by_any_local_checker_or_tokens491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05FixedTapeReification491.lean`: `each_accepted_g05_full_wire_reveals_a_successful_fixed_original_tape_before_local_replay491`, `any_checked_fixed_g05_tape_accepts_exactly_the_independently_exact_reports_after_local_reification491`, `checked_fixed_g05_report_reflects_roots_and_all_original_model_evidence491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05LateReportReification491.lean`: `any_constructed_g05_late_report_wire_reuses_the_exact_receipt_and_checks_in_the_old_entry491`, `late_g05_emitter_reifies_all_and_only_exact_reports_on_any_checked_fixed_tape491`, `equivalent_g05_report_rows_emit_exactly_the_same_local_token_list491`, `staged_g05_fixed_reification_returns_the_same_wire_on_equivalent_report_serializations491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05LateTokenEmitter491.lean`: `independent_exact_g05_local_protocol_and_emitter_imply_decoded_coverage491`, `g05_ordered_local_reemission_preserves_the_exact_assembled_report_for_any_equivalent_claim491`.
- `lean/Yulang/GeneralDeclarativeI65I74G05StagedWitness491.lean`: `staged_g05_builder_preserves_the_original_finite_receipt_and_unchanged_acceptance491`, `executable_staged_g05_witness_exists_exactly_for_independently_exact_claims491`, `staged_g05_witness_is_unchanged_by_equivalent_observation_serialization491`.
- 既存 Lean は `lean/Yulang.lean` の import 11 行追記のみ。`lean/Audit.lean`、README、旧入口、固定 G05Goal の定義は不変。

## 検証・公開

Lean 4.35.0（`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）。Yulang の委譲なし。モデル・使用量は不明。

- 固定公開 commit から今回追加の production 11、Audit 4 を取り直し、15 全てで Git blob とローカルバイトを一致させた。その分離した overlay で `lean --trust=0 -DwarningAsError=true -o <対象.olean> <対象.lean>`。A/B/C 全て exit 0。公開 39 個の `#print axioms` は、依存なしまたは `propext`、`Classical.choice`、`Quot.sound` の部分集合。新しい Audit は別の Audit に依存しない。
- 対象だけ `lake --no-cache build --wfail Audit.Cycle491I74G05FixedTapeProofs`、`… Audit.Cycle491I74G05FixedRouteProofs Audit.Cycle491I74G05ZeroFixedReceiptActual`、`… Audit.Cycle491I74G05StagedProofs`。2/3/2 jobs、各 exit 0。C481・C487・C488・C489・C490 の固定旧 Audit 9 を取り直した三組の厳格 Lean 回帰も各 exit 0。
- 今回および旧回帰対象の import 閉包は、リポジトリ source 4658 件の SHA を照合、欠落・未解決 import とも 0。これは全依存のビルドではない。全体 Lake build、`tools/verify-lean.sh`、実機は未実施（全体検証は監督役の範囲）。禁止構成を追加しない。

固定公開バイト検査ログの SHA256: A `4aec29f6643b31e310edc2776ebd9f431b03de6295fe4ed878db58ad29984cdb`、B `a1546f461bd8c78c26d9cc8b574da684d5871eacb21029edb777c62fa7039776`、C `bb94598a9b21d0a1a193f29b4f7de9b85ebe945a52b6d208913ecb4b9444c008`。依存 SHA 一覧ハッシュ: `45b7b5032d38115d06a8ff992231eb107563756d134268953289c37badc57bc8`。

`work/dots-main` のみ。権威 `dc51fb0613f5df358f1ff4cc86a39dff22981a8b`（常設指示 `7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4`、I-100 inbox `5dbffec4b4d8b9b6664230cb5f7773b9b9d71301`）と前周の完了報告を読み直した。予定枠 `2026-11-28T14:30:00Z`、実開始 `2026-11-28T14:34:46.221Z` UTC、初回心拍 `2026-11-28T14:34:52.968Z`。

心拍・中間公開: 開始 `273b34c413d544e7249552ffbed4e5e99b0b23cd`、+10 `0d9d5a70cca2a4b5ab05b1ea27740dae4842171f`、+20 `79a5f4ef25be8b1952b32fa03cf634abdb1026a5`（Lean `78b553e49b0c33dd8c2825999ad906d62e471977`）、+30 `d7fae893e9b8853de2ecb2206001ad3ff3840e14`（Lean `41feab03cc458a7581c3e0df54d6c327d33c6f3a`）、+40 `47f9d6680c344b2e64eb6974e63cf834d0e8107c`（Lean `c02ad9fd80a4bfd33fc839c4e298f3c48dd684d0`）。+40 時点の差分 19 パス、追加 17、変更は集約 import の追記と心拍のみ、既存削除なし。最終は報告 1 パスを追加し完了心拍を更新するだけ。

固定読み戻し不変: `GeneralDeclarativeI65I74G05Goal487.lean` `f55081ccf832b142f39f69b4766910548e8f4626`、`GeneralDeclarativeI65I74G04Entry485.lean` `4d64aef638d0c54b039f27f90a5bc193a667fe3a`、`GeneralDeclarativeI65I74FlatDispatch481.lean` `d573dd1a7a5a8e4593009fb83ab86a3831b0b06e`。既存 Audit 集約、README と inbox も前周最終に一致。

+45 再取得 `2026-11-28T15:19:47.320Z` UTC でも権威、inbox、作業先端、検証済み Lean tree が一致。報告時刻 `2026-11-28T15:24:46.222Z` UTC、実開始から 50 分。照合・チャット報告も 55 分以内。
