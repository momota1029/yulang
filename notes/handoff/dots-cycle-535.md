# dots cycle 535: G21 の混在する引数を、元の型・効果行・実引数の位置から読む

## 確認した範囲

C443 G21 のうち、**元の見えている宣言、要求中の引数位置、直接の native endpoint、実際の宣言モード**を読む側を進めた。旧 C441 の `ref _ 'a` と一般の候補選出や旧 `DeepRead` は変更していない。この周の実例は、型引数と効果行引数が混在する宣言済みの nominal constructor である。

- `site_check_exact` と `mode_evidence_recovers_original_formal_at_same_ordinal`：型と効果行の並びや変性は、証人の言い分ではなく、コンパイルした宣言本体と実引数の同じ位置を読む。任意の finite arity で両側の引数列を検査。未使用の slot も元の kind を要求し、数値名が同じでも型と行の二つの channel を潰さない。欠落・並べ替え・重複は通らない。
- `candidate_tape_uses_same_visible_declaration_at_each_actual_input` と `original_projected_operand_keeps_its_written_argument_ordinal`：元の可視一覧の同じ宣言を、全入力の元の順番で読む。元の `Int` と `Bool` をそれぞれ別の入力にも、一つの nominal 内の二つの子にも置いた。両方の子が同じ value kind でも交換を受理しない。原典の primitive 登録と両端の明示的な同じスカラーを要求する。元の位置を、候補が選ばれたという主張に使わない。
- `exact_original_mixed_literal_window_in_every_fitted_model535`：実際に別々の native slot から読んだ比較は、旧 ordinary 行を別に満たすすべての適合モデルで成り立つ。中心の native syntax は仮定しない。Int 葉の receipt と kind tape が成功していても、独立な符号つき効果行の順序が不成立なら全体の比較は成立しない。旧 compiler が一つの row 比較と四つの Int 比較を実際に出す例で、この差を確認した。

## raw 位置と旧診断の境界

- 新しい **局所的な flat projection** は、元の変数と両側で実際に照合できた primitive 子だけを元番号のまま生む。`all_flat_raw_visits_are_root_or_an_actual_rigid_position` により、任意個の rigid 子がある場合も raw の訪問先は根またはその実位置に限る。型の同一性や文字上の名前一致で新しい訪問を足さない。実例で、未訪問の変数の自己ループは pattern K2 にならず、実 rigid 子の自己ループは、根が非再帰でもその投影上は K2 になる。
- 元の raw root に循環があっても局所 kind / scalar receipt が通る対照を示した。従って、receipt の成功は旧選出とは別。既存の centered translator は子の scalar を単独で読めるが、今回の mixed parent を読めない。`the_positive_mixed_projector_does_not_overlap_the_old_centered_translator` で、この非重複を同じ published source から任意の成功例について証明した。新しい投影の K2 を旧候補テストの結果と同一視せず、既存の診断・優先規則はそのままにした。

## 独立な規則とその限界

- `the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule` は任意の入口・テープで、局所投影が通ることと、元の各 `var` または primitive の明示点を使う独立な operand 証拠が揃うことの同値を示す。同一の元候補・引数について、同じ適合モデルで確認した別の genuine origin receipt は、kind テープと投影結果を変えない。
- さらに、ordinary 行で上下の型を両方向に指定して**すべての適合モデルで変数が Int と同値**でも、片側が変数なら今回の literal-only projection は通らない実例を確認した。型意味の等価性は元の literal 構文や raw 訪問の証拠ではない。この `none` は拒否診断ではない。

## 未確認と次の手

これは flat で直接の authored endpoint を持つ場合の検証であり、旧 `DeepRead` に新しい scalar constructor を追加したものではない。任意のネスト・row tail・未確定変数・別名経路、関連型の書き込み付き候補、G10 の signed 選出への採用、実機では未検証。既存 legacy Base に限定し、Float および B3 rank-2 lowering は未主張。次は公開候補の元の raw projection を供給する規則と、その診断をいつ採るかを別々に確認する。質問なし。使用量の枠は不明。全リポジトリ Lake・verify-lean.sh・Rust 実機は実行していない。

## 検証と公開

- 開始 2026-11-30T10:32:13.733Z。integration ae2aa3d64d3acc662ac07ba802a46395e0327e5c、開始時 work/dots-main 84f633e072a3a69beee98662df5b654e15b57113、standing 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 inbox 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 開始と10分ごとの確認: 0 分 852a998bd6fc585f8f76fc60252364a85feb7b2b / 10 分 e9ab3c969a82a7b9364d288d91263945bcb24b0b / 20 分 5c1b655342e90732fcb7f6fee1dcc1c256775ac3 / 30 分 fe4736e5e52712affcee423204a6d35aa5dc85a2 / 40 分 93e7903d48fc6e2266d6f0fa403b67e93bb2bdb0 / 50 分 c77fff477176bc994cb18394159f215d444b5504。
- 保護 116 blob を読み戻して不変を確認。追加対象と既存の import 追記・心拍以外の差分なし。開始枝に直接依存 6 件が存在することも確認。元の依存と回帰テストのソース 3811 件について作業環境復旧後に Git blob と再照合した。
- Lean 4.35.0。GitHub から読み戻した新規 23 モジュール、専用監査 6 本を、同一バイト列から別出力先に依存順で再コンパイル。厳格な集約と focused lake build --wfail は終了 0（7 jobs）。73 公理照会は標準公理のみ。
- 旧 C357 の分散・区間監査と C365 State を元の blob のまま再監査し、全 3 本が終了 0。46 照会。Cycle357Variance 88d26b0a2eef87f77766c37535d09b957142cb6d (18) / Cycle357FullInterval a04400c89bb47d53aeca2145aec2f0d7f20289f8 (24) / Cycle365State 28cc941ea48849278bb3df4aed67575f685c85b8 (4)。

### 中間公開

- ordered-kind-sites: 526d5ff427b6fdda6257908aefe491dd813ecc33
- authored-rigid-literal: 7bf5d1c4358616f07a96aaf85be08b9f20dd2ad9
- ordered-full-candidate-input: 648271dde008f385403cce9bcfa1d10a667992b8
- exact-raw-footprint-and-legacy-boundary: 95acb0905cefd1261dcf5be6d43703acbde6219c
- multiple-rigid-positions: 2cd2a299aee62d6334b2ad8d55cbcea111558ae6
- independent-flat-rule-and-model-boundary: f1c8feaac33ece061d79a19a575a218c8cbceb00

### 追加ファイル

- lean/Yulang/GeneralDeclarativeI65I74G21OrderedKindSite535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OrderedKindTape535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21MixedFixture535.lean
- lean/Audit/Cycle535G21OrderedKind.lean
- notes/design/dots-cycle-535-g21-ordered-kind-sites.md
- lean/Yulang/GeneralDeclarativeI65I74G21RigidIntSite535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AuthoredKindInput535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ActualOriginal535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidComparisonBoundary535.lean
- lean/Audit/Cycle535G21RigidOriginal.lean
- lean/Yulang/GeneralDeclarativeI65I74G21LiteralWindow535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidScalar535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21WholeKindTape535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21Controls535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TwoOriginalArguments535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TapeFidelity535.lean
- lean/Audit/Cycle535G21WholeOriginal.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidRawFootprint535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidRawControls535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21CheckedRawProjection535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OldPriorityBoundary535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ProjectionDisjointness535.lean
- lean/Audit/Cycle535G21RawProjection.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AllRawSlots535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TwoRigidChildren535.lean
- lean/Audit/Cycle535G21MultiRigid.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ProjectionFidelity535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21IndependentProjection535.lean
- lean/Yulang/GeneralDeclarativeI65I74G21VariableScalarBoundary535.lean
- lean/Audit/Cycle535G21IndependentProjection.lean
