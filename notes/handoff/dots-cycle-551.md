# C551: 固定 G20/G21 と G 全行の一覧

I-107。C550 で先に固定した `G20Goal` / `G21Goal` および既存 Lean・spec は編集していない。旧選出の実 trace、元の宣言にある窓の列、各窓の検査という三段を分け、次の境界で進めた。変更先は private `work/dots-main` のみ。

## 確認した結果
**固定した二つの命題を、前提を増やさずに証明した。**
- `fixed_G21_goal_for_all_original_declared_inputs551 : G21Goal`。任意の元の問題・結果・可視 ordinal に対し、旧 exact election、実宣言長、全 declared 窓の元順・非空、各窓内の元引数と written kind/payload を有限 Bool で検査する。通ることと元の独立な `G21AuthenticSelected` は同値。
- `fixed_G20_goal_for_all_original_declared_windows551 : G20Goal`。任意の元の問題・結果・可視 ordinal に対し、同じ元の全窓について、木・引数列・crossing 列から計算した有限 fuel で任意深さの証明書を検査する。通ることと独立な `G20AuthenticSelected` は同値で、通った任意の窓は同じ元のすべての適合モデルで物理端点と宣言比較の意味を持つ。実行版は `sizeOf` に依存せず、`sizeOf` はアルゴリズムの停止証明にだけ用いた。
- 二つの定理は固定 `SourceSupply522`・元の選出・局所比較と正の K2 札を入力に取る。実例から独立な任意の有限 tape に関する定理であり、これらの入力の一般的な生成ではない。

## 実例と I-107 の局所 K2

- 証明書の元窓列が足りない、順序が違う、重複で元列と一致しないときは、G20/G21 とも受理しない。実 C534 の中間・内側の元比較は、固定した深さの上限を渡さず、新しく計算した fuel で受理する。C534 外側の legacy invariant を新しい範囲に混ぜていない。
- 一つの assignment ごとに、双方向の宣言的等値だけの区間と、実構造辺を交互にたどる正規形を示した。厳密な戻りは実構造辺を一つ以上含む。等値の歩行だけでは拒否しない。
- 実 source 側と両方向に対応する有限代表表が入力される場合、有限表上の正長閉歩道と元の厳密な戻りは同値。重複する開始頂点を消して正長を保った簡約ができるので、頂点数以下の検索で十分。全位置 unused の実宣言には一頂点・厳密辺なしの表を構成した。数値表では二頂点の cycle と片方向の一辺、真の自己辺と等値だけを区別した。任意 source の有限表を生成する定理ではない。
 
- さらに、元ソースの同じ有限表が各適合モデルで正確に解釈できると独立に照合したときだけ、その表から既存の正の K2 札を作れるようにした。調べられない端点を成功させない。全位置 unused の登録済み nominal はこの供給を実際に構成でき、同じ名札番号の ordinary スロットは供給対象外。これは診断の否定札ではない。

## 目標に含めていないこと

- 旧選出の実証明、supplied 型／効果行・ordinary の書かれた葉の照合、unused を消した局所の正の K2 札は固定命題への入力。一般 compiler からこれらをすべて供給することと、条件付き checker の証明を混同しない。証明書の失敗は言語の新しい拒否ではない。
- C534 外側の legacy invariant metadata は declared と見なさない。本物の宣言モード・継承 invariant・必要 crossing を混ぜない。新しい既定モードを足さない。
- I-107 の宣言に沿って使われない引数は観測しない。全 source の最小商 K2 同値、モデルごとの道か全モデル共通の道か、rank-2 lowering、実行処理系では未確認。新しい意味論の決定・質問なし。
- [G 全行一覧](../design/dots-cycle-551-g-line-inventory.md) に閉鎖の前提と範囲外の行先を記録。C443 の原表は変更せず、今の節参照を直した。`G03b`、`GD`、`G04Entry` と共有 supply の未証明部分を、局所の実例で埋めたとは数えない。

## 次に接続する箇所

C537 の `native_table_checker_is_sound_and_complete_for_the_scoped_original_graph537` は列挙済みの元表の検査、C538 の `erased_graph_equals_exact_bidirectional_comparison_of_all_finite_declared_unrolls538` は閉じた点の有限展開の比較である。両者から直ちに今回の被覆が出るわけではない。次は同じ実元 occurrence に対して、(1) 正当な等値移動と実辺移動の到達範囲が表の代表で閉じること、(2) 表の各 strict 辺に元の辺があり、行座標と値座標を取り違えないこと、を限定的な既存 fixture から接続する。C539 の同じ実トポロジーでも二適合モデルで行の戻りが異なる対照を残し、モデル間の合成判断を勝手に追加しない。

## 検証・公開

- 実開始 2026-12-01T02:28:52.711Z、封印操作 2026-12-01T03:19:06.415Z。開始時 work ba2a6f070661870097ba2f75392a83329ffb0f66、開始時・終端 integration a3a04e04b967f3c8b9f319b1ffaf65b70b0b296a、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-107 5e07982b36bc3d7b887b0d7505b96219144da7a9。前周の公開 40 パスを開始時位置で照合した。
- 心拍（経過分 / 提出 commit）: 0 bbdb65c16fe882a23218891b58357f5f4990115f / 10 c053f5161f050a69dfd283fb9e36901545a2ff22 / 20 7b99a737f5bb9eb63df802670d3b947435478311 / 30 86c8325c5334bfc20a8d0d4f839533f2d3b477a4 / 40 35560e93840274930730d8a9462e79618945600d / 50 092111f2894b9dcb92334b4302180132217b4ab8.
- 公式 Lean 4.35.0。個別 `lean --trust=0 -DwarningAsError=true -j 1 -M 4000` と専用監査は全7組終了0、41件は標準公理のみ。公開済みソースの byte／Git blob を同じ入力と照合。最後の追加前の6本は公開 byte の再生成・集約38件・専用 Lake 7 jobs が終了0。追加1本は公開前の個別 strict と byte 照合まで。全7本の一括再試験結果 124 / pending / pending（0 のみ完了）。全体ビルド・`tools/verify-lean.sh`・CI・Rust/Yulang2 実機は未実行。
- 同時実行の時間枠で初期の分割テストは timeout 124。試作では nested syntax の `sizeOf` が計算用にコンパイルできないことを検出した。公開版は停止の尺度と同じ `sizeOf` を実行に使わず、木と二種類のリストを相互に再帰して構造燃料を数える。試作・エラーを検証済みファイルに含めない。実行用 backing object の既存依存には前周までのキャッシュを再利用。使用量の枠は不明。
- 仕様・旧 Lean への削除・書き換えなし。既存 Lean の差分は集約 import の末尾追記だけ。固定 G20/G21 と既存 direct import を work 開始参照に照合。設計と一覧、今回のコード、公開監査は以下に列挙。

### 実際の公開

- 初期設計 0e4959d221b26587354db3067d2b08877303082f
- 全行一覧 37895e608faa28139fe66023edc04c828cbb17a0
- close-the-two-frozen-goals-with-original-roster-and-computed-tree-fuel: 5e9a6e17a186cef284bf5a8255142b06a55a6856
- certify-original-window-controls-and-count-only-strict-k2-edges: 242435c45fe4000e4e33f93b1813492a3a74c6c3
- calculate-strict-return-exactly-in-a-faithful-finite-cover-of-one-model: 9f02062d26fdff56a9abd530a467dd834412ef6f
- route-an-audited-finite-snapshot-to-the-existing-positive-k2-input: 329fa9323ff7670a5c247ba66bd3d834635e54bb

### 既存 direct import の blob

- lean/Yulang/GeneralDeclarativeI65I74G21CheckWholeInput550.lean db2f9eae8304aa1597ea0f28b7ac0123a4fee12b
- lean/Yulang/GeneralDeclarativeI65I74G20FiniteTreeAvailability550.lean 200fc5911c2d8fc8614a5116da41adb70d6095e2
- lean/Yulang/GeneralDeclarativeI65I74G20ActualThreeLevelCertificate550.lean f5ce5f64ace02dcaa210da6e93c613a2866e972f
- lean/Yulang/GeneralDeclarativeI65I74I107DeclaredK2Boundary550.lean 109204eeba84385f4ced9dd6fd0c8ccfc3fbe012
- lean/Yulang/GeneralDeclarativeI65I74I107UnusedPath550.lean 91a3236f133a0d688cc92ea412050743019c7451

### ファイル

- notes/design/dots-cycle-551-g20-g21-composition.md
- notes/design/dots-cycle-551-g-line-inventory.md
- lean/Yulang/GeneralDeclarativeI65I74G20G21Composition551.lean
- lean/Audit/Cycle551G20G21Composition.lean
- lean/Yulang.lean
- lean/Yulang/GeneralDeclarativeI65I74G20G21OriginalControls551.lean
- lean/Audit/Cycle551G20G21OriginalControls.lean
- lean/Yulang/GeneralDeclarativeI65I74I107CountedPaths551.lean
- lean/Audit/Cycle551I107CountedPaths.lean
- notes/design/dots-cycle-551-declared-k2-counted-walk.md
- lean/Yulang/GeneralDeclarativeI65I74I107QuotientCover551.lean
- lean/Audit/Cycle551I107QuotientCover.lean
- lean/Yulang/GeneralDeclarativeI65I74I107FiniteCycle551.lean
- lean/Audit/Cycle551I107FiniteCycle.lean
- lean/Yulang/GeneralDeclarativeI65I74I107PhantomCover551.lean
- lean/Audit/Cycle551I107PhantomCover.lean
- notes/design/dots-cycle-551-k2-finite-cover.md
- lean/Yulang/GeneralDeclarativeI65I74I107PositiveCoverReader551.lean
- lean/Audit/Cycle551I107PositiveCoverReader.lean

### 公理監査の全対象

- Yulang.I107FixedGoals550.checkG21Whole551_exact
- Yulang.I107FixedGoals550.fixed_G21_goal_for_all_original_declared_inputs551
- Yulang.I107FixedGoals550.explicit_certificate_size_bounds_every_nested_checker_branch
- Yulang.I107FixedGoals550.finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate
- Yulang.I107FixedGoals550.checkG20AtEndpoints551_exact
- Yulang.I107FixedGoals550.checkActualNestedWindow551_exact
- Yulang.I107FixedGoals550.checkG20Whole551_exact
- Yulang.I107FixedGoals550.fixed_G20_goal_follows_from_executable_finite_certificates551
- Yulang.I107FixedGoals550.the_computed_budget_supplies_an_executable_test_of_every_finite_certificate551
- Yulang.I107FixedGoals550.fixed_G20_goal_for_all_original_declared_windows551
- Yulang.I107FixedGoals550.a_missing_reordered_or_duplicated_g21_ordinal_cannot_pass_the_whole_checker551
- Yulang.I107FixedGoals550.a_missing_reordered_or_duplicated_g20_ordinal_cannot_pass_the_whole_checker551
- Yulang.I107FixedGoals550.ThreeLevel.represented_original_nested_certificate_checks_at_the_computed_budget551
- Yulang.I107FixedGoals550.prepend_declared_equality_to_counted_path551
- Yulang.I107FixedGoals550.prepend_declared_equality_run_to_original_path551
- Yulang.I107FixedGoals550.the_flag_of_an_original_quotient_path_is_exactly_its_positive_structural_count551
- Yulang.I107FixedGoals550.a_counted_path_restores_the_original_quotient_path_and_its_flag551
- Yulang.I107FixedGoals550.a_declared_return_is_exactly_a_cycle_with_positive_original_edge_count551
- Yulang.I107FixedGoals550.equality_runs_compose551
- Yulang.I107FixedGoals550.equality_runs_reverse551
- Yulang.I107FixedGoals550.counted_walk_prepend_equality_run551
- Yulang.I107FixedGoals550.counted_walk_append_equality_run551
- Yulang.I107FixedGoals550.declared_equality_run_preserves_support_and_key551
- Yulang.I107FixedGoals550.an_original_counted_walk_maps_to_the_finite_cover_at_the_same_length551
- Yulang.I107FixedGoals550.a_finite_walk_lifts_to_the_same_original_count_between_representatives551
- Yulang.I107FixedGoals550.a_finite_cover_cycle_iff_the_original_strict_return_in_the_same_model551
- Yulang.I107FixedGoals550.finite_walk_has_exact_source_trail551
- Yulang.I107FixedGoals550.finite_source_trail_recovers_a_walk_at_its_length551
- Yulang.I107FixedGoals550.a_vertex_in_the_source_trail_starts_a_nonempty_suffix551
- Yulang.I107FixedGoals550.a_repeated_source_vertex_can_be_erased_without_erasing_the_last_step551
- Yulang.I107FixedGoals550.a_nonempty_source_trail_has_a_nonempty_nodup_representative551
- Yulang.I107FixedGoals550.every_positive_finite_walk_has_a_representative_within_the_vertex_count551
- Yulang.I107FixedGoals550.exactLengthGraphWalk551_spec
- Yulang.I107FixedGoals550.finiteCoverReturn551_spec
- Yulang.I107FixedGoals550.computed_cycle_in_a_faithful_finite_cover_is_exact_for_one_model551
- Yulang.I107FixedGoals550.no_actual_strict_edge_leaves_the_equality_support_of_an_all_unused_nominal551
- Yulang.I107FixedGoals550.computed_singleton_phantom_cover_does_not_report_a_strict_return551
- Yulang.I107FixedGoals550.a_two_vertex_strict_cycle_is_detected_but_a_single_outgoing_edge_is_not551
- Yulang.I107FixedGoals550.originalFiniteCoverAsPositiveBoundary551
- Yulang.I107FixedGoals550.originalAllUnusedNominalCoverReader551
- Yulang.I107FixedGoals550.a_real_unused_declared_root_yields_positive_k2_without_accepting_an_unsupported_ordinary_slot551
