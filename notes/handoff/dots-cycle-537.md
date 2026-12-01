# Yulang dots-main cycle 537: 元の型付き閉表と、別展開でも変わらない最小商

I-106 を確認し、現行 I-93 の「等しい型への再訪」を調べるため、C536 の元行付き証拠を、型・効果行が混ざる小さな再帰例まで延長した。今回の「等しい」は、有限閉表の全順序子構造をあらゆる有限深さで観測して一致すること。これは本番 K2 の等しさを決めたという意味ではない。

## 一周の成果

1. 元の nominal 行の各引数を、元の順番・宣言された値／効果行の種別のまま検証する。構造観測には unused も含める。一方、検査対象として実際に降りる proper visit からは unused を除く。同番号の「値 5」と「効果行 5」は別の点。型の ground 色は実際の上下限や inline literal、空効果行の色は元の該当上限から読む。未確認の引数を素通りさせない。
2. 元 State の二つの nominal 定義が同じ子型 5 を指す例を作り、その State を満たす旧カーネルの実際の regular model を構成した。元のグラフでは最初の根に入る辺がないが、根と型 5 は全有限深さで同じ構造を観測するので、最小商では根に戻る。独立に検査対象となる第4引数 Int は戻らない。両方の証明書を同じ元表から再生できる。
3. 一行が合っても、同じ別名クラスの全定義を読んだことにはならない。同じ model が満たす別の元定義を足すと、先頭の一行だけを見る旧入口は通るが、全定義の literal チェックは答えを返さない。別の行番号・誤った種別・等しさの証拠欠落はすべて拒否。本物の行位置と全順序子の等しさを確認できると、全定義を検査して正負を再生できる。
4. 正しく対応づけた別展開に切り替えると、元の閉グラフに実際の自己辺が増える。それでも全頂点・全深さの観測と、すべての頂点について商で戻るかどうかは変わらない。一般の一頂点の置換でも、対応する子を同じ商クラスにとれば、元の最小商をそのまま再利用できると証明した。

5. 両方の親について元宣言が unused とした位置を実際に読み、その位置だけ消す別の実験では、根の商での戻りが消えると確認した。単なる色や型比較の差ではなく、この相対的な判定の符号が変わる。検査用の比較であり、言語としてどちらを採るかは変更していない。設計差は [質問ノート](../questions/2026-11-30-cycle537-unused-and-minimal-k2.md) に残した。

## 残った境界

- 構造観測と宣言比較を同一視できない。unused の値を Bool から Str に変えた fixture は、どの解釈でも両方向に宣言比較できるが、全順序子の構造観測は深さ2で異なる。先に I-93 が必要とする型同値との一致範囲を証明し、採用する K2 の判定と切り離す。
- 今回の有限表は対応が取れる元 nominal 行・直接の型付き参照・専用の ground 証拠に限定。未解決や表外の式を埋める一般抽出、すべての元モードの網羅、root／proper／signed roster の統合、G10 release/election の変更は未実施。Rust の判定と既存の公開境界は変更しない。

使用量の枠は不明。

## 検証・公開

- 実開始 2026-11-30T12:26:24.931Z。開始時 integration ae2aa3d64d3acc662ac07ba802a46395e0327e5c、work/dots-main 2c37c58c312277e9a0d8527200c11958574e797d。常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 開始、実時間 10、20、30、40、50 分の公開心拍: 0 2791b49f6956c02402829edda345d274793f716c / 10 aa9cb1c41bea15d47a3f644a3d136f7e4c432bc7 / 20 68df8af3f58d47f6233ba39dcd51f526ea23577a / 30 a1165cc4ca7423e0eb9e7bc7d63b88e3645777ee / 40 438d716cb61c7461c8e967b1f7c0c41df774dab8 / 50 783cfbdf838a4d6db4eab1f0d7d1d84bde6fe0fa。
- 仕様 roles と既存照合 oracle の読み込み blob: 2732b1d76476e382489803943a9f44fa18aef544 / 0d75bdb801151589d5aeef453fd6b7dfa414baec / a3d903781fef0691b773f886ba8976a6b4ac871d / 2574477aae4173d0e3e9fdc3057278ce97c18eed。
- 公開 blob から再取得した 29 新モジュールと専用監査10本を Lean 4.35.0 の別出力先で依存順に構築。各 `lean --trust=0 -DwarningAsError=true`、集約、監査専用 `lake build --wfail` は終了0（11 jobs）。87照会は標準公理のみ。全 Lake・verify-lean.sh・CI・Rust 実機は未実行。
- 検証済み依存の旧作業枝の既存5035ソースを開始 tree と Git blob 単位で再照合して再利用。新規ファイルの直接の既存 imports 3 件も開始枝で確認。凍結 72 blobs は不変。既存 Cycle524MixedSignedBoundary 361a1e808461c0c4ddb70df70d2ffdb30fc08943 (5) / Cycle524OriginalSignedElection 8bd9ba94d185ee9a9c83a53bf5015541e844872a (9) / Cycle536G21OldReceiptAndElectionJoin adfd6e90e39353d1e7f3da98f62b5fe39b19ada4 (7) / Cycle536G21LegacyGeometryBoundary b8916e866acd8aea0fce498b3e4c3b11b237a933 (11) を開始時と同一バイトで再監査して終了0。

### 中間公開

- complete-typed-observation: 283468b11eba906121fbbd5ce0d4dbd839bd8020
- qualified-all-vs-proper: 29b27cea472a1e574684ff714cf6953e0e0d5bc4
- exact-grounded-native-labels: a45454c437a2ede896cbfaff3b57083cbad423cb
- automatic-ground-and-semantic-boundary: 4962a88abe8b7c9567f12d8fc88bf36c98509d84
- sorted-closed-quotient: 139c4c08668ec236cc66410ae9b89a8236f54462
- source-backed-mixed-cycle: 5e93d02cabe3f851a94e60129c997eadea0cce62
- separate-root-and-proper-visit: 086df250c604f5ff7a8f10b356b478a11ec727e5
- cover-all-defining-rows: 4813eb88a1e18b122083f371319e2dbabd9991fe
- alternate-minimal-partition: 739b7cbc5a7238c02c2384b5f1708e057e91d22c
- unused-erasure-boundary: d8015ef102971546ac3f1e64934b02181fc2ec10

### 追加した正本

- lean/Yulang/GeneralDeclarativeI65I74G21FullTypedObservation537.lean
- lean/Audit/Cycle537G21TypedObservation.lean
- notes/design/dots-cycle-537-g21-typed-observation-table.md
- lean/Yulang/GeneralDeclarativeI65I74G21QualifiedOperand537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21SameNumberFixture537.lean
- lean/Audit/Cycle537G21QualifiedOperands.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GroundTypedLeaf537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GroundColorFidelity537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OrderedGroundTable537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GroundedSourceFixture537.lean
- lean/Audit/Cycle537G21GroundedSource.lean
- lean/Yulang/GeneralDeclarativeI65I74G21DiscoverGroundEvidence537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AutomaticGroundTable537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GroundedStarGraph537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GroundedNativeView537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21UnusedObservationBoundary537.lean
- lean/Audit/Cycle537G21GroundViewAndBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TypedFiniteGraph537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21MixedFiniteReturnFixture537.lean
- lean/Audit/Cycle537G21SortedFiniteReturn.lean
- lean/Yulang/GeneralDeclarativeI65I74G21PlannedTypedEdges537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21NativeGraphTickets537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OriginalFiniteTypedTable537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AuthoredMixedRecursiveFixture537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AuthoredMixedRecursiveModel537.lean
- lean/Audit/Cycle537G21SourceBackedMixedCycle.lean
- notes/design/dots-cycle-537-original-typed-table-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G21ScopedProperGroundVisit537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ScopedProperReturnFixture537.lean
- lean/Audit/Cycle537G21SeparateRootAndProper.lean
- lean/Yulang/GeneralDeclarativeI65I74G21CompleteRawAlternatives537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21FittedRawAlternativeFixture537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21FiniteAlternativeAlignment537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OwnedAlternativeReceipt537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AlignedAlternativeCoverage537.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RecoveredAlternativeFixture537.lean
- lean/Audit/Cycle537G21OriginalAlternativeCoverage.lean
- notes/design/dots-cycle-537-original-alternative-coverage.md
- lean/Yulang/GeneralDeclarativeI65I74G21AlternativeQuotientInvariant537.lean
- lean/Audit/Cycle537G21QuotientInvariant.lean
- notes/design/dots-cycle-537-alternate-minimal-partition.md
- lean/Yulang/GeneralDeclarativeI65I74G21ErasureBoundary537.lean
- lean/Audit/Cycle537G21ErasureBoundary.lean
- notes/questions/2026-11-30-cycle537-unused-and-minimal-k2.md
