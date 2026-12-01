# C553: invariant の有限区間で、同じ型を通して使える条件

C552 の質問に対する言語方針は保留のまま。比較したのは既存の ordinary carrier と単一 invariant value 引数の正しい数式。C550 の G20/G21、C551 の被覆、spec、実装上の判定は変更しない。

## 確認したこと
- 有限個の ordinary 型区間について、全部に入る共通型が存在することは、**任意の下端が任意の上端以下**と同値。対角（各区間自体の整合性）も含む。共通型は下端全部の union を元の型項のまま組めばよく、空族は bottom。他のどの共通型よりも下にある。固定の同じ有限族については、各 assignment で共通型が存在するなら、この同じ書かれた union がそれぞれで通る。
- 登録済みの単一 invariant value 引数に普通型区間を入れた場合、既存の比較は二つの区間が一つの型を共有できることと同値。全対を比較すれば全体の共通型を構成できるが、隣接を比較するだけでは足りない。既存 [bottom,bottom]・[bottom,any]・[any,any] の対照で実 kernel の両隣の比較を残し、全体の共通型は否定した。二ブロックをまとめるときは、両内部の比較に加えて、各側の下端 union が反対側の全上端以下になる **両方向** が必要十分。
- 既存 `G20OrdinarySupply` の契約のもとで、元の型項リストの全順序対について指定された事実を読む有限 checker を構成。受理すれば全適合モデルで同じ構成の型項がすべての区間に入る。C534 の実データで四つの物理行 (31≤32,31≤34,33≤32,33≤34) を順に読め、最初の行を全部にコピーすると通らないことを確認した。同じ実状態に適合モデルが存在し、そのモデルでも二つの元区間に対する型項を構成できた。

- 区間の集合が同じなら列挙順に依らず、下端 union の結果は意味的に同値。元の物理 receipt の再配置は別で、各位置の記述を端点まで照合し、元の全位置を漏れなく対応させたときだけ、元の受理結果をそのまま移せる。並びの違いを理由に事実を捏造しない。

## 境界と次
ここで得るのは上下関係を満たす **型項** であり、その型の実行時の値や、もともと source に現れた一つの物理ノードを見つけたという意味ではない。固定済みの区間族に同じ書かれた型項が各適合モデルで通ることと、C545 で保留中の「同じ returning path が全モデルで存在するか」は別。K2 に採るか、複数の nominal・行・非 ordinary 項をどう扱うか、全元ソースから照合票を自動抽出するかは未決・未証明。質問の再提出はしない。

## 検証・範囲

- 実開始 2026-12-01T04:34:05.006Z、封印操作 2026-12-01T05:24:21.619Z。開始 work edb02ce25d57d3bfdf39c8a23e049164012a7431、integration a3a04e04b967f3c8b9f319b1ffaf65b70b0b296a、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-107 inbox 5e07982b36bc3d7b887b0d7505b96219144da7a9。C552 の公開 9 パスを開始位置で照合。
- 心拍（実経過分 / Git commit）: 0 9b2595e7382ad71df99a5605c76d73b2a905b064 / 10 767ddda89edd9c36f4585e48044d7827526ff08c / 20 6c9a720ba4a8ad93c6f5d394f02163b65ad04c77 / 30 b33d82bf96cc51d6194a07623f5f5d6ed60bfe02 / 40 c3fe9c2f88043f64cf99a821129d668f3d9ed8b8 / 50 f0aca28731a4525f8855e4dcbc3bc0d6a04c7175.
- Lean 4.35.0。新規本体 3 本と専用監査の個別 strict（`--trust=0 -DwarningAsError=true`）は終了0、全 20 照会は標準公理のみ。公開 Git blob の byte 再照合済み。公開再取得後の再生成・集約公理監査・`lake --no-cache --no-ansi build --wfail` 専用ターゲットは順に 0 / 0 / 0（0 のみ完了）。
- 全体 Lake・`tools/verify-lean.sh`・CI・Rust/Yulang2 の実機は未実行。既存のビルド済み依存を再利用。使用枠不明。既存 Lean の削除・書換えなし（新規公開時の集約 import 追記のみ）、spec 不変。

### ファイル

- notes/design/dots-cycle-553-shared-invariant-witness.md
- lean/Yulang/GeneralDeclarativeI65I74I107CrossBounds553.lean
- lean/Audit/Cycle553I107CrossBounds.lean
- lean/Yulang/GeneralDeclarativeI65I74I107SourceOrdinaryPackets553.lean
- lean/Audit/Cycle553I107SourceOrdinaryPackets.lean
- lean/Yulang.lean
- lean/Yulang/GeneralDeclarativeI65I74I107CommonTypeReindex553.lean
- lean/Audit/Cycle553I107CommonTypeReindex.lean

### 固定した直接 import

- lean/Yulang/GeneralDeclarativeI65I74I107SharedActualWitness552.lean 5eaac9b31eb6abc039fe03748985d83a2089b22b
- lean/Yulang/CommonNominalFullConstructors.lean fad3965526424c73833bc98bae67effd4261ed6c
- lean/Yulang/GeneralDeclarativeI65I74G20OriginalFacts550.lean 10d65665d1f57af33e8929dbb42076ebdcad5b99
- lean/Yulang/GeneralDeclarativeI65I74G20ActualReport534.lean d14cb50b1ec6f6d1a65e47ebdbea570e467eb9d4

### 中間公開

- 初期設計 0bab0f8c74c4d6d65be022e324381303a840e8e1
- prove-the-exact-finite-common-type-criterion-and-check-real-source-facts 84065b47c8d6960ef91e947ce9019edbd6178e36
- separate-semantic-window-order-from-physical-receipt-indices f2090f762ba3dc3de788b78fa48f02f4f92d6ce1

### 公理監査

- Yulang.I107FixedGoals550.the_constructed_lower_union_is_below_exactly_the_common_upper_bounds553
- Yulang.I107FixedGoals550.every_written_lower_bound_is_below_the_constructed_lower_union553
- Yulang.I107FixedGoals550.one_common_type_implies_all_cross_bounds_including_the_diagonal553
- Yulang.I107FixedGoals550.all_cross_bounds_make_the_lower_union_a_common_actual_type553
- Yulang.I107FixedGoals550.finite_windows_have_a_common_type_exactly_when_all_cross_bounds_hold553
- Yulang.I107FixedGoals550.the_canonical_common_type_is_below_every_other_common_type553
- Yulang.I107FixedGoals550.the_same_written_union_works_in_each_assignment_where_the_fixed_family_has_a_common_type553
- Yulang.I107FixedGoals550.on_ordinary_windows_one_invariant_comparison_has_one_actual_join_witness553
- Yulang.I107FixedGoals550.the_whole_finite_family_has_one_type_iff_every_pair_of_invariant_windows_compares553
- Yulang.I107FixedGoals550.the_two_verified_adjacent_invariant_steps_do_not_supply_a_witness_for_all_three553
- Yulang.I107FixedGoals550.merging_two_blocks_needs_both_directions_and_each_internal_check553
- Yulang.I107FixedGoals550.the_join_for_a_joined_block_is_equivalent_to_joining_the_two_chosen_terms553
- Yulang.I107FixedGoals550.checkSourceCrossMatrix553_is_exact_for_each_ordered_leaf_receipt
- Yulang.I107FixedGoals550.a_checked_source_matrix_yields_the_same_written_union_in_every_fitting_model553
- Yulang.I107FixedGoals550.no_edge_only_control_can_validate_the_source_matrix_for_the_three_extreme_windows553
- Yulang.I107FixedGoals550.OriginalOrdinaryBlock553.the_four_original_diagonal_and_cross_facts_check_but_copying_one_fact_fails553
- Yulang.I107FixedGoals550.OriginalOrdinaryBlock553.the_original_two_windows_have_the_same_constructed_type_in_a_genuine_fitting_state553
- Yulang.I107FixedGoals550.the_constructed_type_is_unchanged_up_to_subtyping_when_the_same_windows_are_listed553
- Yulang.I107FixedGoals550.the_common_type_property_depends_on_the_actual_windows_not_their_enum_order553
- Yulang.I107FixedGoals550.source_cross_receipts_can_be_reindexed_only_using_the_same_ordered_operands553
