# Yulang C516 — G07 の元ソースを有限のフレームで保持する

## 結果

実開始 15:27:09 UTC、50〜55 分の公開枠内で封印。I-104 の 3 サイクル中の 2 本目。ChatGPT（モデル名・使用枠は不明）、Lean 4.35.0。旧 `G07Goal`（C508）と新 `G07Goal515` は変更していない。元の選択とリテラル書込み行は書込み前のものを使い、その**同じ行を書いた後**の全適合だけを判定した。完全な `G07Goal515` の証明ではない。

元の三つの自然数列を受け取る `checkPostwriteFlat516` では、既存の平坦チェック・raw 側優先の判定・cross tag と、元の実木に対する `proposeFlatWrites509` の結果を保持する。成功したら、その木が実際に出した行だけを適用して適合を検査する。別の報告を選んだり、値変更の許可を追加したりしない。

任意の厳密な元の選択報告について、候補枠を有限の表現へ移しても、報告全体・リテラル書込み各行・書込み後に適合するモデルが変わらないことを証明した。この有限表現は head の正規化後の束縛名に加え、where の元の名前、元の節と等式の ID、引数・捕捉の位置、明示／既定のスロットを保持する。B6 出力は先に読み手へ渡さず、元のフレームから復元した。正規化で消える変数も、元の名を参照する読み取りのために残す。

有限なフレームデータの数値表現について、元の宣言から ID を復元し、捕捉・引数・where ペイロードを元の境界で読み取ることを示した。長さの不一致や末尾の余分なデータは受理しない。この表現は既存の `G07Wire` を置き換えない。候補を選ぶ権限も数値列からは作らない。

## 反例で区別した二つの主張

- C509 の同じ元の報告は、書込み後に int 側が適合し、str 側は適合しない。有限な正規化済みフレームだけの読み手でも同じ報告・同じ書込み行になり、間違った target と where の省略は拒否された。
- 既存の G06 台帳のフレームだけからは C509 の報告を読み出せない。さらに、使わない target 関数だけが異なる元のフレームを全部、固定された有限表に格納することはできない。一方、この報告を出す代表の木は有限表で読める。したがって必要なのは全ての証拠木の列挙ではなく、**各報告につき有効な代表を一つ**読めること。これらは `G07Goal515` 自体への反例ではない。

C509 の別の厳密なアンカーでは、葉の名前 10 の head が見た捕捉は (21,21,21) のまま、本体は (95,21,96) になる。元の選択に必要な中心、報告とリテラル行は一致し、本体側の異なる三座標も数値フレームの読み戻しが保持する。C510 の pinned head 用入力と本体フレームの入力を無条件に併合してはいけない。元の等しい三座標で同じ報告を出す代表もあるので、全報告の被覆そのものへの反例ではない。

## 残り

`PostwriteFrameCoverageFromFixedSupply516`: 固定された到達可能な元ソースから、各元の選択報告につき有効な代表フレームを読み出す。この実装では、元の候補 tape、head の配置根拠、C507 のチェックを接続する必要がある。元の報告が既に与えられていれば有限表を作れるが、それだけでは元ソースからの一様な読み出し器にはならない。次回はこの一点を優先する。最初に C507 の `SourceAuthority507.visits` と `SourceCertificates507.localReceipt` の実データを、C509 の `OriginalSelectedFrame509` に必要な tape・選出・宣言の証拠に照合する。既存 C510 の `readEventsFromPinnedInputs510`（有効な placement・固定ヘッド入力・非肯定の証拠が渡された場合）と `readActualJoinedEvent510`（実際に書かれた単枠 join）を、任意の anchor ごとの代表生成と混同せず再利用する。前者の独立入力が同じ元要求・位置から来ること（head の入力と本体入力を区別すること）、後者の written event が実ソースから供給されること、両者の優先を変更しないことは別途必要。where の捕捉と読み出し位置には C507 の `findOriginalWhereInputs507`・`findOriginalWhereArg507` を再利用する候補があるが、それら単独から実選出を得たとは主張しない。閉じなければ I-104 どおり残りを一つの命題として固定した上で G08 に進む。

質問ノートなし。旧ファイルの削除・変更なし（集約 import と心拍の追記・更新を除く）。性能・ベンチマークは実施していない。X4 の Rust 側は現行ローカルの読み手が対象の open-record tail を扱えないため、新たな照合結果はない。


## 主要定理

- `exactly_original_report_coverage_is_needed_for_this_executable_envelope516`: 任意の固定問題・台帳・読み手について、この実装の報告ごとの受理 iff は元の選択報告の被覆にちょうど対応する。
- `unchanged_selected_wire_exists_iff_at_least_one_exact_original_anchor_has_its_cells516`: 各固定の選択報告について、正規の wire が少なくとも一つあることは、対応する厳密な元アンカーが一つあって、各事象が元の要求の添字で読めることと同値。
- `finite_anchoring_alters_neither_the_original_literal_report_nor_the_postfit_models516`: 任意の実アンカーと任意のモデルで、有限フレームへ移したとき、リテラル行は一致し、書込み後のモデル適合性は同値。
- `parsing_the_original_nat_frame_payload_has_an_exact_consumption_boundary516`: 任意の実フレームと任意の自然数列の接尾辞について、当の元宣言を用いる読み手は正確なペイロードと未消費の接尾辞を返す。
- `the_frozen_postwrite_goal_follows_if_the_actual_source_supplies_report_coverage516`: 名前付きの `PostwriteFrameCoverageFromFixedSupply516` を仮定すれば、定義を変えずに `G07Goal515` が従う。今回はこの仮定そのものを証明していない。


## 検証と公開範囲

- 固定 integration/m1-final: `33ecb111b792c9ab5475830b2dfc203251e80f49`。integration を二親で反映した開始点: `d797c624ee4121c9bc792d280874397a56106d43`。差分は上流の I-104 inbox `78bf97602f835ac34aca0f40b4e9120c2263552d` のみ。凍結 G07 blob: 旧 `d634582d5954faf69236e14b1df1ea2c2b2734c2`、新 `bb65031226c7ce828ce6f0661d3f906717d4c229`。
- 封印前の確認: `2143607aa04bf38e63b607fcebdac7c4a370b2d2`。差分は 42 パス（新 Lean モジュール 20、追加監査 10）。旧ソースは変更せず umbrella は追記のみ。
- 公開 blob と一致する全20ソースを Lean 4.35.0、`--trust=0 -DwarningAsError=true` でコンパイル。公理照会 89 件は標準 Lean 公理の範囲内。先行9グループの集約検査と対象のみの `lake build --wfail` は終了 0（10 jobs）。末尾の head/body 例は公開 blob に照合した個別ソースを再コンパイルし、同一 blob の個別公理監査3件はローカルで確認した（下記89件に含む）。末尾を加えた集約ビルドは封印判定に用いていない。全体 `verify-lean.sh`、全体 Lake、CI/Rust、統合・既定経路切替は今回行っていない。
- 正規公開グループ（SHA / 公理照会）:
  - envelope: `579755fc4928afcf92ebe72f39fd455eeb0baa5e` / 5
  - coverage: `20eaf7aabda8bab0e430c76b5d254d724fb6a886` / 2
  - ledger: `4f9685f55b387b46e15380d96711ad90a38fc4c9` / 4
  - frames: `ce4a583ad2a7cd7607f040f0e0ff505e5cd275bd` / 4
  - variants: `765700b8b2c741867aaa1ead9ce6c81db13e7353` / 5
  - footprint: `c1e8eb11d436845e75d7b3f1b3ebab53e4ed8c94` / 16
  - normalization: `c87622605e2092ab64a6e262ffeaea4af1c2ffa3` / 26
  - sourcecells: `382adc3f2c78db0c0c0433b5950f8e09cfdaf7a3` / 13
  - numeric: `98e3c25c72a5cf50ebf0c7d96a598b39ce2a9376` / 11
  - headbody: `7e22f389da98e511856a5a3f63e073d1d00c5549` / 3

## 追加ファイル一覧

- envelope: `lean/Yulang/GeneralDeclarativeI65I74G07PostwriteFlatEnvelope516.lean`、`lean/Audit/Cycle516OriginalThreeListPostwriteEnvelope.lean`、`notes/design/dots-cycle-516-postwrite-envelope.md`
- coverage: `lean/Yulang/GeneralDeclarativeI65I74G07SelectedReportCoverage516.lean`、`lean/Audit/Cycle516ExactReportCompletenessBoundary.lean`、`notes/design/dots-cycle-516-selected-coverage-boundary.md`
- ledger: `lean/Yulang/GeneralDeclarativeI65I74G07LedgerFrameBoundary516.lean`、`lean/Audit/Cycle516ActualG06LedgerCounterexampleForAReader.lean`、`notes/design/dots-cycle-516-ledger-is-not-the-g07-event-catalogue.md`
- frames: `lean/Yulang/GeneralDeclarativeI65I74G07OriginalFrameExtraction516.lean`、`lean/Audit/Cycle516OutputFreeOriginalFrameTableRoundTrip.lean`、`notes/design/dots-cycle-516-event-reads-from-actual-frames.md`
- variants: `lean/Yulang/GeneralDeclarativeI65I74G07FrameCoverageIsNotAllProofTerms516.lean`、`lean/Audit/Cycle516IrrelevantLeafCoordinatesAndExactReport.lean`、`notes/design/dots-cycle-516-unused-frame-coordinates.md`
- footprint: `lean/Yulang/GeneralDeclarativeI65I74G07FiniteFrameObservations516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07CheckedFrameFootprint516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07AllAuthoredExpressionReads516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07RawWhereFootprint516.lean`、`lean/Audit/Cycle516ExactFiniteFrameObservationFootprint.lean`、`notes/design/dots-cycle-516-finite-frame-footprint.md`
- normalization: `lean/Yulang/GeneralDeclarativeI65I74G07FiniteFrameSameOriginalWrites516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FiniteFrameTreeFootprint516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FiniteFrameResidualSite516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FiniteOriginalReportAnchor516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FiniteFramePostFitIdentity516.lean`、`lean/Audit/Cycle516FiniteFramesKeepOriginalReportsAndPostfitModels.lean`、`notes/design/dots-cycle-516-same-report-from-finite-raw-footprint.md`
- sourcecells: `lean/Yulang/GeneralDeclarativeI65I74G07AcceptedPostwriteRowsAnchor516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07ReachableSourceCellCoverage516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07NormalizedActualReportChecks516.lean`、`lean/Audit/Cycle516ReadOneReachableOriginalAnchorAndNoOtherWrites.lean`、`notes/design/dots-cycle-516-reachable-selected-source-production.md`
- numeric: `lean/Yulang/GeneralDeclarativeI65I74G07PositionalFrameWords516.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FlatFramePayload516.lean`、`lean/Audit/GeneralDeclarativeI65I74G07FrameNumeric516AxiomCheck.lean`、`notes/design/dots-cycle-516-positional-frame-words.md`
- headbody: `lean/Yulang/GeneralDeclarativeI65I74G07SeparateHeadBodyCaptures516.lean`、`lean/Audit/GeneralDeclarativeI65I74G07HeadBodyCapture516AxiomCheck.lean`、`notes/design/dots-cycle-516-head-and-body-capture-separation.md`
