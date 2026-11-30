# dots cycle 536: 混在する元引数から、全候補席と実 raw 子位置を読む

C535 の G21 の続き。型引数・効果行・primitive が混在する **元の flat な宣言**について、引数ごとに手で receipt を渡す段階から、元の候補と物理位置を保った全列の生成まで進めた。G10 の選出器、raw root の優先、spec、凍結済みソースは変更していない。

## 元の全入力・全候補列

- **源泉の健全性・完全性**。任意の State・Request・可視候補・実引数位置について、`discovery_is_exact_for_all_authored_origin_pairs536` は、元の宣言から kind 列を読み、上下の実 origin の有限候補を対象にした出力と、同じ候補・引数の独立な `AuthoredFlatProjection` が同値だと示す。型や効果の名前・番号から receipt を作らない。別引数の origin、誤 issuer、順序違いは通らない。二つの本物の origin pair があるなら、列挙では両方を記録する。
- **全列の健全性・完全性**。`generated_original_tape_replays_without_a_supplied_origin_cert536` は、全入力の生成が成功すれば、元の arity と引数 ordinal を保ち、元の checker にコードを再現することを証明する。`automatic_whole_roster_exists_exactly_when_all_original_flat_source_is_available536` は、任意の FullProblem の全可視席について、その条件と完全な roster の生成存在を結ぶ。自動・外部の別 receipt が同じ適合モデルに対応するなら、物理候補、宣言、出力されるコード全列は不変。
- **実例と対照**。実 Int / Bool の二引数を元の位置のまま生成・再生。物理席 1 に別 role がある実例で、可視 0,1 は物理 0,2、宣言 ID 91,94 のまま。読めない rival が一つあると先頭の読取りは可能でも全列は失敗し、その rival を除いたり mismatch と記録したりしない。row 5 と value 5 を上下の実端点の同じ型・行位置から区別し、tag を入れ替えれば失敗。

## 既存の signed reader とは別

- **具体的な反証（補助）**。同一の自動生成済み元入力列でも、未訪問変数にだけ輪がある場合と、実 rigid 子に輪がある場合で C535 の raw `PatternK2` が反転する。従ってこの範囲でさえ、生成した入力列だけを見て raw の判断はできない。これは最小化後の言語 K2 の反例ではない。
- **旧 Query・幾何・署名の境界（健全性）**。C456 は旧 centered translator より広く、宣言済み単引数の covariant 例も読む。その実呼び出しを確認し、今回の元状態で arity が単引数でないときは、任意の準備表・位置表・許可を渡しても C519 の元の全候補 signed producer が `none` になることを証明した。新しい query を強制的に渡しても、旧 C471 はその親を記述できず、旧 planner が成功した場合の proper-key 列は空。これは安全の根拠ではない。実 raw 観測にもその多引数 nominal が残ると旧 graph は `unresolved`、旧全体 quotient checker はどの証明書にも `none` を返す。現物の raw 行は実際に読み出せ、別の scalar 子は読めるので、単なる入力欠落ではない。
- **既存 G10 の再利用条件（健全性・完全性）**。`exact_native_source_roster_can_reuse_the_existing_signed_election_contract536` は、別途与えた独立で完全な signed 証拠と型付き候補列が、生成した元候補と同じ物理順に揃うことを示す。旧 raw root が安全、実 signed 戻りが全席でなし、保留なし、真の match が一つのときに限り旧選出が返る。新しい signed 証拠を生成した、あるいは混在する実例を旧 G10 で選べた、とは言わない。

## 元の raw 位置に接続した範囲

- 元の lower の物理位置の読みから、同じ元 nominal の異なる arity・キーを弾き、全 raw 子を source の順序と並べた。中心・上端・同じ内容を持つだけの別位置で代用しない。実 Int query の子 #3 は元 raw 変数 15 に対応し、変数 binder の子 #2 は rigid 位置として返さない。
- 元の raw 行の子 #3 に直接書かれた Int では、旧 inline descent は読めないが、`existing_inline_scalar_replay_is_exact_at_the_real_raw_equation_and_path536` により、残存する **同じ行番号・同じ物理パス** から局所的に読める。元 raw が Bool の対照、名前だけで指す子を inline と偽装した対照は失敗。raw の行、名前、edge は新設していない。inline 位置と等しい再帰型の最小グラフをまだ計算していない。

## 未確認と次の手

C443 G21 の flat・直接 primitive の部分のみ。任意のネスト、row tail、出力 release を含む新しい signed 証拠の全生成、実言語の受理・拒否への採用は未証明。I-93 の等しい型を同一点とする K2 には、(1) 元 raw と native の型付き child を完全に列挙するグラフの権威、(2) 同じ有限グラフの等価類と各 path の終点、(3) 全物理候補 signed への合成、が残る。旧候補を取り除いたり、未読を陰の bit にしたりしない。Yulang2 の監査 x-oracle と spec §6.2–6.3 は読み分けたが、この mixed fixture を旧または現 Rust 実機で動かしたわけではない。使用量の枠は不明。質問なし。

## 検証・公開

- 実開始 2026-11-30T11:26:27.698Z。開始時 integration ae2aa3d64d3acc662ac07ba802a46395e0327e5c、work/dots-main f92bebe39f36b5d53d809d13c2db0ebdcfd94e72。常設 7ae4d68d2ac7df80d1eadbd061dadd2296faf4c4、I-106 2a9987042f07809d3b73e4388cfa4b2bd36c24b4。
- 最初の心拍の道具が前周の開始時刻を誤って埋めたため、開始直後の marker と続く早すぎた三件は不正確。既存 commit を書き換えず、実開始時刻を 650fed43bdd09d4e17ae47a18b56901cb7ab5e42 で訂正し、以降実時間 10、20、30、40、50 分で記録。start 650fed43bdd09d4e17ae47a18b56901cb7ab5e42 / 10 bce8faf12647cb95a2f203d63f624562c6eb7d9d / 20 67c38b469e0f76a75a27c10aed8ac8d861b5bbe8 / 30 17e894d23fe10112b6c9fc426b33ea634a1462da / 40 b369f3545d6c1e0c6f4a545521ab1cc5c240c33d / 50 d02120c9506568cdd6b0135eddd5c7b902f1f14b。
- 公開 blob から取り戻した 24 新モジュール・専用監査11本を Lean 4.35.0 で別の出力先に依存順でコンパイル。各 `lean --trust=0 -DwarningAsError=true`、集約、監査専用 `lake build --wfail` は終了0（12 jobs）。68照会は標準公理のみ。全 Lake・verify-lean.sh・Rust 実機は未実行。
- 作業枝に一致する既存 3834 ソースの検証済み成果を再利用し、追加の既存依存1177ソースは Git blob 照合後に trust 0 / warnings-as-errors で構築。直接既存 imports 10 件を開始枝で照合。凍結 52 blobs は不変。既存 Cycle524OriginalSignedElection 8bd9ba94d185ee9a9c83a53bf5015541e844872a (9) / Cycle524MixedSignedBoundary 361a1e808461c0c4ddb70df70d2ffdb30fc08943 (5) を開始時と同一バイトで再監査して終了0。

### 中間公開

- whole-source-inputs: 9d0745a2cab625f3dd11ef7e4e2ce434cdeb6774
- derived-authored-inputs: 9500a30a595c2e798d54aa6d78333c51054e5fe2
- proof-cannot-assert-geometry: 4f3c4d4e257b7c95fcc08ff2186a9ef72d4cc9a3
- original-physical-roster: 48a80a8a12ec08451ba86e9cce0e0179f38bcc30
- typed-slots-and-roster-invariance: 66bab04fcaa71ce6a66ab5e1f8f16ca1b6a4c83b
- legacy-query-and-quotient-boundary: 3840fa2f0a145ae819e58a3ee9e607e06b9c4ccf
- old-signed-producer-and-g10-join: 652788896aebf69850d7f8be6eb4ff63bdc9e4a9
- actual-lower-frontier: fe1a5cd940e3fef6aec5eb403a70b857e3f1e633
- retained-inline-literal: 1ecbbecf06817a053b7ccc985ea8555caf8056a3

### 追加した正本

- lean/Yulang/GeneralDeclarativeI65I74G21WholeProjection536.lean
- lean/Audit/Cycle536G21WholeProjection.lean
- notes/design/dots-cycle-536-g21-to-g10-source-seats.md
- lean/Yulang/GeneralDeclarativeI65I74G21ProjectionDiscovery536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21WholeDiscovery536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AutomaticTapeReplay536.lean
- lean/Audit/Cycle536G21ProjectionDiscovery.lean
- lean/Audit/Cycle536G21AutomaticTape.lean
- lean/Yulang/GeneralDeclarativeI65I74G21DiscoveryNeedsGeometry536.lean
- lean/Audit/Cycle536G21DiscoveryNeedsGeometry.lean
- lean/Yulang/GeneralDeclarativeI65I74G21PhysicalSeat536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ProjectedRoster536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21ProjectedSeatFixture536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AutomaticRoster536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21AutomaticRosterFixture536.lean
- lean/Audit/Cycle536G21OriginalPhysicalRoster.lean
- lean/Yulang/GeneralDeclarativeI65I74G21TaggedEndpoints536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RosterWitnessInvariance536.lean
- lean/Audit/Cycle536G21TaggedEndpoints.lean
- lean/Audit/Cycle536G21RosterWitnessInvariance.lean
- notes/design/dots-cycle-536-g21-geometry-boundary.md
- lean/Yulang/GeneralDeclarativeI65I74G21CenteredBoundary536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OpenGeometryBoundary536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21GeometryBoundaryFixture536.lean
- lean/Audit/Cycle536G21LegacyGeometryBoundary.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OpenCompilerBoundary536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OldSignedProducerBoundary536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21SignedRosterJoin536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21SignedProducerFixture536.lean
- lean/Audit/Cycle536G21OldReceiptAndElectionJoin.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RawFrontier536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RawFrontierFixture536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidChildLocator536.lean
- lean/Yulang/GeneralDeclarativeI65I74G21RigidLocatorFixture536.lean
- lean/Audit/Cycle536G21RawFrontier.lean
- lean/Yulang/GeneralDeclarativeI65I74G21OriginalInlineRigid536.lean
- lean/Audit/Cycle536G21OriginalInlineRigid.lean
