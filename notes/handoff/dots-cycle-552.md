質問あり: `notes/questions/2026-12-01-cycle552-invariant-intermediates-k2.md`

# C552: 宣言された invariant 区間と K2 の有限被覆

I-107 の unused を消す判断は維持する。C550 の固定 G20/G21、C551 の条件付き証明と検査器を変えていない。比較したのは実型に関する規則と、既存 Lean が保持する端点記述の ambient な到達条件であり、新しい選出／拒否の実装ではない。

## 確認した結果
- 一つの宣言済み invariant value 引数があると、点 [bottom,bottom] は [bottom,any] と双方向に比較でき、[bottom,any] は点 [any,any] と双方向に比較できるが、二点は互いに比較できない。 `invariant_same_is_not_transitive_on_real_endpoint_descriptions552` は実 kernel の上下関係を使用し、任意の同じ一つの assignment に対する定理。表外の区間が一つ入るだけで C551 の ambient 被覆の閉性・キー分離は変わる。
- `even_a_literal_unary_invariant_point_on_an_ordinary_type_has_no_finite_ambient_cover552`。一つの value invariant パラメータを登録した名義型に普通の型を点として入れると、もとの語彙に依らず ambient の支持は全 variant tag の子を経由せざるを得ない。異なる tag の普通の型は同じ等値列には入り得ない。したがって有限個の代表に割り当てられない。この結論に試験用の追加辺は不要で、追加辺が一切なくても成立する。未使用の引数を見た結果でも、未知の native 変性の仮定でも、任意の source についての断定でもない。
- 元表に制限した経路は ambient の経路を与え、逆は (等値と構造辺の) 閉性を別途証明したときに成立する。同じ一点に戻る試験用の追加辺を与えた比較では、ambient は厳密に戻るが登録した元二点に限った探索では戻らない。この辺は言語処理系から抽出したものではない。未登録を反証とは数えない。

- 各窓に一つの実型が共通して入れば四つの比較条件が従う。二つの移動で別々の実型を取ることは可能だが、[bottom,bottom]、[bottom,any]、[any,any] のすべてに同じ実型を置くことはできない。これは一つのモデル内だけの量化の区別であり、C545 の量化順の結論ではない。

- C535 の物理的に検証済みの四位置の混在 fixture にも同じ障害がある。元の row covariant、unused value、unused row を完全にそのままにし、実位置3の使用中の invariant value だけを中継に使う。それでもすべての variant tag の ordinary 子へ届き、有限 ambient 被覆にできない。二つの未使用位置を探索しなくても残る。

## 次の接続
元の C537 の実列挙表は登録済みの元頂点を確認し、C538 の等価は閉じた点の有限展開。そのどちらも ambient 区間の中継を無条件に網羅しない。有限の元表に制限する案は、完全な到達閉包または独立に裏づけられた同一実型を別に示すまで、ambient と同一ではない。C545 のモデルの取り方は決めていない。G04Entry、G03b、GD は戻っていない。

## 検証・範囲

- 実開始 2026-12-01T03:30:15.088Z、封印操作 2026-12-01T04:20:33.241Z。開始 task work cdd1f294cf64bf8dc116d02da2cdeee816fd7c56、integration a3a04e04b967f3c8b9f319b1ffaf65b70b0b296a、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-107 inbox 5e07982b36bc3d7b887b0d7505b96219144da7a9。C551 の公開 19 パスを開始位置で照合。
- 心拍（実経過分 / Git commit）: 0 31f624a76620bfebd0fe238c0d2a40cdd0c017c8 / 10 ef8c7ac21ed82f91ca2affbbbd14885a6016ffee / 20 f4873dd122526bdb0d9906406f6a6b7758ce2ec5 / 30 eb7e316b11f9ac94f1a18bf84a24c1bdd02e6434 / 40 066d6b10c9030405c32c70b5c0c68bb0c1412da0 / 50 5c9b7fec0b1798284aef693236cc2e9ccd2aff4e.
- Lean 4.35.0。個別 `lean --trust=0 -DwarningAsError=true` は新規本体・専用監査とも終了0。全27照会は標準公理のみ。公開済み source bytes と新規監査を照合。公開再取得 (source / audit / focused Lake `--no-cache --no-ansi build --wfail`) の結果: 主要 0 / 0 / 0、同じ実型の補足 0 / 0 / 124、元の混在 fixture 0 / 0 / 未完。0 のみ完了。全体 Lake・`tools/verify-lean.sh`・CI・Rust/Yulang2実機は実行せず。使用料の枠は不明。
- 最初の区分ビルドは時間切れ。試作では点と区間の実コンストラクタ、variant の意味の縮約、構造辺の暗黙引数を直した。試作の失敗を公開証明の通過とは数えない。
- 既存 Lean の変更は umbrella import の追加だけ。C551 の検査器と C550/G20/G21、spec に変更なし。削除なし。既存の依存 object は前周までの pin を再利用。

### 反映したファイル

- notes/design/dots-cycle-552-invariant-window-closure.md
- lean/Yulang/GeneralDeclarativeI65I74I107InvariantAmbientAudit552.lean
- lean/Audit/Cycle552I107InvariantAmbientAudit.lean
- notes/questions/2026-12-01-cycle552-invariant-intermediates-k2.md
- lean/Yulang.lean
- lean/Yulang/GeneralDeclarativeI65I74I107SharedActualWitness552.lean
- lean/Audit/Cycle552I107SharedActualWitness.lean
- lean/Yulang/GeneralDeclarativeI65I74I107PhysicalMixedObstruction552.lean
- lean/Audit/Cycle552I107PhysicalMixedObstruction.lean

### 固定した direct 依存

- lean/Yulang/GeneralDeclarativeI65I74I107QuotientCover551.lean 3de68e0fd9ba5dd1466c754cab8c0286436a6c65
- lean/Yulang/GeneralDeclarativeI65I74I107ShallowNoReturn550.lean 96a547dae676920c4e93a222f4ee105707880d40
- lean/Yulang/GeneralDeclarativeI65I74G21MixedFixture535.lean 98225b9294ef02c2d02731f75c361be1e62bb9b4

### 中間公開

- 初期設計 06341375a27eb5f0fe8fb2624a6388a5c47469f4
- prove-the-ambient-invariant-cover-obstruction-and-record-the-design-question 69217200ff5d2afa1cc0bde315d950d177b05cb7
- distinguish-one-actual-witness-from-per-hop-witnesses 634ffc749e4b86a430b271cafad9d46db70dcff8
- apply-the-obstruction-to-the-original-four-position-mixed-fixture 116763cc6952e5c861ac26e7a05af8c97c55a1eb

### 公理監査

- Yulang.I107FixedGoals550.a_point_at_the_lower_boundary_can_move_to_the_whole_invariant_span552
- Yulang.I107FixedGoals550.the_whole_invariant_span_can_move_to_the_upper_boundary_point552
- Yulang.I107FixedGoals550.direct_comparison_of_the_two_invariant_points_requires_the_reverse_comparison552
- Yulang.I107FixedGoals550.an_invariant_span_bridges_points_that_do_not_directly_compare552
- Yulang.I107FixedGoals550.every_ambient_cover_must_keep_the_span_and_coalesce_the_endpoint_classes552
- Yulang.I107FixedGoals550.a_scoped_endpoint_path_is_an_ambient_path552
- Yulang.I107FixedGoals550.an_ambient_path_starting_in_a_closed_original_scope_is_scoped552
- Yulang.I107FixedGoals550.scoped_paths_ignore_extra_edges_whose_sources_are_not_in_the_scope552
- Yulang.I107FixedGoals550.full_carrier_bottom_is_below_any_endpoint_value552
- Yulang.I107FixedGoals550.every_endpoint_value_is_below_full_carrier_top552
- Yulang.I107FixedGoals550.full_carrier_top_is_not_below_bottom552
- Yulang.I107FixedGoals550.ordinary_extreme_endpoints_use_the_actual_kernel_comparison552
- Yulang.I107FixedGoals550.invariant_same_is_not_transitive_on_real_endpoint_descriptions552
- Yulang.I107FixedGoals550.every_well_formed_invariant_window_with_ordinary_bounds_can_move_to_the_same_extreme_span552
- Yulang.I107FixedGoals550.an_ordinary_equality_run_never_changes_the_full_carrier_type_class552
- Yulang.I107FixedGoals550.distinct_actual_variant_tags_do_not_share_an_ordinary_equality_run552
- Yulang.I107FixedGoals550.every_actual_variant_tag_is_ambiently_reachable_from_a_well_formed_invariant_ordinary_window552
- Yulang.I107FixedGoals550.a_well_formed_unary_invariant_window_on_ordinary_bounds_has_no_finite_ambient_cover552
- Yulang.I107FixedGoals550.a_literal_invariant_point_can_move_to_its_degenerate_interval552
- Yulang.I107FixedGoals550.even_a_literal_unary_invariant_point_on_an_ordinary_type_has_no_finite_ambient_cover552
- Yulang.I107FixedGoals550.scope_control_edge_only_starts_at_an_ordinary_node552
- Yulang.I107FixedGoals550.the_ambient_invariant_span_can_enable_a_strict_return552
- Yulang.I107FixedGoals550.the_same_endpoints_with_only_the_original_two_recorded_nodes_have_no_scoped_return552
- Yulang.I107FixedGoals550.one_shared_actual_value_implies_both_invariant_window_comparisons552
- Yulang.I107FixedGoals550.the_two_interval_hops_can_have_separate_values_but_no_value_shared_by_every_window552
- Yulang.I107FixedGoals550.OriginalMixed535.the_checked_four_position_mixed_fixture_reaches_every_variant_via_only_its_actual_used_tail552
- Yulang.I107FixedGoals550.OriginalMixed535.the_checked_four_position_mixed_fixture_also_has_no_finite_ambient_cover552
