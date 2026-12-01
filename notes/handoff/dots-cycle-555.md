# C555: 元の宣言の path から実 centre を読み、同じ fitting model で裏づける

I-107 の独立な補助。C550 の G20/G21・C551 の条件付き閉鎖、および 当初の I-107 のもとで行った検証を記録する。終了直前に I-108 を読み直した。I-108 は区間を端点制約へ分解し、K2 は実際にある端点ノードと辺だけを読む判断。C552 の質問は取り下げ、ambient 被覆・共通型の系列は継続しない。モデルごとの戻りと全モデル共通の一本の問いは、I-108 でも未決。C554 では、既に指定された ordinary 中心の上下の葉が正しいことを検査した。今回は、元の ordinary graph が同じ番号を実際に指しているかを別に検査した。

## 達成したこと

- 既存の DeepRead の value 葉は、余分な葉を足すことなく、実際の binder capture の下端・上端と対応する ValueBind を持つ。値側の反変・共変・不変と、row・unused を全 constructor で分けた。元の capture の「下端 ≤ 中心 ≤ 上端」の両葉が ordinary state にある場合、各実 value 葉でその中心変数自体が任意の fitting model に入る。C534 の実三段 bind8 の centre 35 はこの形。ordinary 構造評価に使えることと、nativeSyntax に centre が載ることは別である。実 fitting model は nativeSyntax 35 を持たない。
- **中心の番号は区間適合や旧候補の一致からは復元できない。** 下端と上端を保った centre の取り換えは既存の DeepRead を再構成できる。C534 の元の端点をそのまま使い、35 を31に入れ替えた旧 SourceHead と AuthoredCandidate が存在し、その CandidateTape も従来の TapedMatch を満たす。実 fitting model では31と35はともに窓に入るが、実 ordinary 型は35が31の部分型でない。これは旧述語からは centre の出所が出ないという反例で、実行中のコンパイラが現在この書換えを行うという主張ではない。
- **元の row ordinal から centre を読む。** 実要求の下端・上端、宣言の単引数構文、実 raw rows の正しい位置を別々に読み、各段で key・起点・次の子が一致するかを照合する。左右が同一の子を指したときだけ返す。元の C534 で左 [0,1,2]、右 [3,4,5] が binder 8 と centre 35 を返す。途中の順序入替、右への左行のコピー、段の省略、存在しない引数位置は不合格。実六行が各 root/key で一意と確認でき、ここでは別順序番号を使う受理可能経路でも別 centre は出ない。旧候補の戻し読みでは、元候補35は通り、同じ窓に入る取り換え31は通らない。
- 実パスの結論を既存の Head320.Read に反映。元の二根は任意の fitting model で、同じ centre 35 を用いた同じ普通型の名義式の意味と等価。ここで使うのは元の raw 行が持つ意味で、宣言変性による区間比較や native centre の有無にすり替えない。
- **centre 35 の上下端も元の葉で検証。** G20 の ordinary leaf checker に、指定された行番号列の上下関係だけを順に読む証拠を渡せる。実行版は順番をチェックし、空列は同じ型項の反射に限る。実の四つの元の窓を通すうち、もう一方の向きに必要な 33 ≤ 31 ≤ 35 ≤ 32 ≤ 34 を元の順序つき葉で検証した。元 centre 35 とこの回覧は通り、順序を壊す葉と、意味の上では入るが元出所のない centre 31 は落ちる。

- 出所の検査を、実要求の二つの origin（issuer と端点 slot を含む）にも結んだ。実元の並びは通り、origin 二位置の交換と centre 31 への取り換えは通らない。
- **同じ型でも記録番号は別。** 元の状態を編集せず、別の試験用コピーに、同じ root/key が36にも進む行を一つ足した。同じ fitting model で35と36は意味上等しいが、左35と右36を指定した照合は共有番号としては通らない。元の組35/35は通る。この対照実験を実コンパイラの生成物・言語の型不一致とみなさない。

## 範囲

元の既存の三段 fixture と、実の ordinary 単引数 raw パス・supplied leaf の局所証明。適合モデルの存在・用途は fixture で確認。候補供給の完全性、任意の source の原始 parser、混在宣言位置の一般的な centre 抽出、native centre の全供給、K2 の拒否・選出は証明していない。新規質問ノートなし。

spec/06-roles.md §6.5 の補記の「実際の引数の名前（中心）」と最新 I-107 を確認。旧監査 x-oracle.md X13–X16 の共有・入れ子の挙動ではこの raw index の出所は観測できない。旧実機は今回回していない。根の拒否や二つの K2 の問いには新規設計を足していない。

検証の途中、相互帰納の扱いを生成された recursor に切り替え、公開用の読取りでは物理行と型の照合を分けた。最初の再取得版の個別 source と集約公理監査は通ったが、専用 Lake の初回ハーネスは実行中のスクリプト差し替えで終了127。初回を合格に数えず、確定した別ハーネスで集約ターゲットを検証した結果を下に記載する。

### 終了時の I-108

実行中に integration が ccaec85aaea40378198cd1917e101b96244545cc へ進み、差分は inbox だけ。新しい inbox blob は d1762c7bd9781cdc98a9e5b46ea4c9305a4afd34、Standing は同じ。成果の最後の GitHub 反映も最終の厳格監査もこの確認より前で、新しい研究・コード追記はしていない。次回 C556 は一覧を基に前提を外す順と量化された目標の提案だけを書き、実装・証明へは着手しない。+50 の心拍はこの同時更新を照合後、実経過 51 分で反映した。

## 検証・範囲

- 実開始 2026-12-01T06:30:00.001Z、封印操作 2026-12-01T07:22:10.333Z。開始 work 7e1bc8496ec9bc4ec3c785894c8c6b167eaf4a7b、integration a3a04e04b967f3c8b9f319b1ffaf65b70b0b296a、常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-107 inbox 5e07982b36bc3d7b887b0d7505b96219144da7a9。C554 の公開 25 パスを開始位置で照合。
- 心拍（実経過分 / Git commit）: 0 3892537da65a07bae2662414c0132520c608b2c4 / 10 4f06a73f4ea44e51f06e329db765de79607ce4a4 / 20 456173ad329d786bc79105793ef1c8a2bfcb296e / 30 877c9dc8d18611c32c9918daa0fb8b49710e47fd / 40 cf889452e433efb909c2939bdf9945d6635be5ff / 50 f83fb0ee0cec400b9409e58083f1e7491e39c328.
- Lean 4.35.0。新規本体 12 本と専用監査の個別 strict（`--trust=0 -DwarningAsError=true`）は終了0、全 33 照会は標準公理のみ。公開 Git blob の byte 再照合済み。公開再取得後の再生成・集約公理監査・`lake --no-cache --no-ansi build --wfail` 専用ターゲットは順に 0 / 0 / 0（0 のみ完了）。
- 全体 Lake・`tools/verify-lean.sh`・CI・Rust/Yulang2 の実機は未実行。既存のビルド済み依存を再利用。使用枠不明。既存 Lean の削除・書換えなし（新規公開時の集約 import 追記のみ）、spec 不変。

### ファイル

- notes/design/dots-cycle-555-original-named-centre-read.md
- lean/Yulang/GeneralDeclarativeI65I74I107OriginalDeepValueLeaves555.lean
- lean/Audit/Cycle555I107OriginalDeepValueLeaves.lean
- lean/Yulang/GeneralDeclarativeI65I74I107OriginalCapture35Fixture555.lean
- lean/Audit/Cycle555I107OriginalCapture35Fixture.lean
- lean/Yulang.lean
- lean/Yulang/GeneralDeclarativeI65I74I107RawCentreOrdinalPath555.lean
- lean/Audit/Cycle555I107RawCentreOrdinalPath.lean
- lean/Yulang/GeneralDeclarativeI65I74I107CentreRebindingBoundary555.lean
- lean/Audit/Cycle555I107CentreRebindingBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74I107PairedSourceCentreRead555.lean
- lean/Audit/Cycle555I107PairedSourceCentreRead.lean
- lean/Yulang/GeneralDeclarativeI65I74I107RawOrdinaryChain555.lean
- lean/Audit/Cycle555I107RawOrdinaryChain.lean
- lean/Yulang/GeneralDeclarativeI65I74I107SourceNamedCentrePacket555.lean
- lean/Audit/Cycle555I107SourceNamedCentrePacket.lean
- lean/Yulang/GeneralDeclarativeI65I74I107CentrePathDeterminacy555.lean
- lean/Audit/Cycle555I107CentrePathDeterminacy.lean
- lean/Yulang/GeneralDeclarativeI65I74I107RawCentreReadSemantics555.lean
- lean/Audit/Cycle555I107RawCentreReadSemantics.lean
- lean/Yulang/GeneralDeclarativeI65I74I107CandidateReadback555.lean
- lean/Audit/Cycle555I107CandidateReadback.lean
- lean/Yulang/GeneralDeclarativeI65I74I107OriginBoundSourceCentre555.lean
- lean/Audit/Cycle555I107OriginBoundSourceCentre.lean
- lean/Yulang/GeneralDeclarativeI65I74I107SemanticAliasCentreControl555.lean
- lean/Audit/Cycle555I107SemanticAliasCentreControl.lean

### 固定した直接 import

- lean/Yulang/GeneralDeclarativeI65I74I107OriginalCentreWitness554.lean bd797aba906121cdc4e1ce3476ce91004c8c508e
- lean/Yulang/GeneralDeclarativeI65I74G20RawUnaryVisits534.lean 921e45ea871d5ff6d484582057ac61ad86b4ab3d
- lean/Yulang/GeneralDeclarativeI65I74NestedInvariantSource440.lean 5c1455d90c018653f3af7867a69d90562c67b033
- lean/Yulang/GeneralDeclarativeI65I74I107PinnedSourceCentre554.lean f035da66d18c8624b111f7ba67f56e3872ada819

### 中間公開

- 初期設計 bc3d9d2f8903046942bb5b6deac929a109905eff
- prove-fitted-meaning-of-the-centre-named-by-the-original-deep-read ee008c1678ab0033a59bab33dbd1d281eff71987
- derive-the-real-central-id-from-source-ordinals-and-test-the-old-rebinding-gap 268c97ca59306e3b3a751bb25a1659833f795cdd
- verify-chained-source-bounds-for-the-unique-recorded-centre fc519a36f157a6da2586d47317b3b8a44415f2c2
- show-why-a-matched-old-candidate-still-needs-source-centre-readback 65e01f80ec65b41cf63698b400754a6b2504c9dd
- bind-source-origins-and-separate-physical-identifiers-from-semantic-aliases 96a91a3bf7f55b138fde4ba4fd8b255eca3ef3ec

### 公理監査

- Yulang.I107FixedGoals550.original_deep_read_attests_every_value_leaf555
- Yulang.I107FixedGoals550.the_recorded_binder_centre_fits_the_actual_leaf_when_its_written_bounds_are_present555
- Yulang.I107FixedGoals550.actual_deep_value_leaves_all_use_the_recorded_centre_of_their_binder555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_real_nested_binder_uses_the_authored_centre35_in_all_fitting_models555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.each_written_side_of_the_original_binder_has_centre35_in_its_window555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_actual_ordinary_centre35_does_not_need_a_separate_native_syntax_entry555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.variable31_and_the_recorded35_both_fit_but_are_not_mutually_subtypes555
- Yulang.I107FixedGoals550.readUnaryEquation555_is_the_exact_raw_nominal_row
- Yulang.I107FixedGoals550.the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555
- Yulang.I107FixedGoals550.a_successful_raw_centre_path_has_one_ordinal_for_each_declared_constructor555
- Yulang.I107FixedGoals550.deep_read_inhabitation_cannot_distinguish_centres_at_identical_endpoint_slots555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_same_original_endpoints_admit_both_recorded35_and_a_rebound31_in_the_old_head_shape555
- Yulang.I107FixedGoals550.paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.actual_six_raw_rows_identify_binder8_and_centre35_and_reject_wrong_order555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.raw_source_has_centre35_even_though_rebound31_can_rebuild_the_old_declared_read555
- Yulang.I107FixedGoals550.raw_subtype_chain_reads_exactly_ordered_original_facts555
- Yulang.I107FixedGoals550.a_chain_of_original_subtype_facts_has_model_meaning555
- Yulang.I107FixedGoals550.the_chain_leaf_checker_reads_only_original_ordinary_subtyping_facts555
- Yulang.I107FixedGoals550.passing_the_combined_check_links_the_recorded_variable_to_raw_paths_and_fit555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.original35_has_both_physical_source_paths_and_actual_transitive_leaf_receipts555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_named_source_checker_supports_variable35_in_both_original_orders_in_every_fit555
- Yulang.I107FixedGoals550.verified_unary_key_determinacy_compares_only_physically_recorded_children555
- Yulang.I107FixedGoals550.passing_ordinal_paths_for_the_same_written_pattern_cannot_disagree_under_raw_determinacy555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_original_six_raw_rows_leave_no_alternative_centre_on_a_successful_ordinal_route555
- Yulang.I107FixedGoals550.exact_unary_path_constructs_the_existing_original_actual_read555
- Yulang.I107FixedGoals550.verified_raw_route_has_actual_source_semantics_under_the_original_head_model555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_two_original_nested_roots_use_the_same_named_expression_in_every_fitting_model555
- Yulang.I107FixedGoals550.accepted_candidate_centre_replays_the_physical_paths_of_its_own_declared_head555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_rebound_candidate_passes_the_old_tape_but_fails_source_centre_readback555
- Yulang.I107FixedGoals550.source_centre_readback_preserves_the_original_occurrence_issuers_and_bound_slots555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_original_endpoint_issuer_route_accepts_only_the_correctly_positioned_named_centre555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.the_separate_control_can_fit_two_semantically_equal_but_physically_different_child_ids555
- Yulang.I107FixedGoals550.OriginalCapture35Fixture555.semantically_equal_child_ids_do_not_turn_a_distinct_source_path_into_same_identifier555
