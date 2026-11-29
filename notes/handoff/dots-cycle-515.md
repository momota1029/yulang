# Yulang C515 | I-104：書込み後のモデルを読む G07Goal515 を固定

道具: ChatGPT（モデル名は不明）、Lean 4.35.0、GitHub アプリ; 委譲: なし。使用枠の数値は不明。予定開始 14:30 UTC、約 50 分の作業枠で封印。

## I-104：今回の本線（3周のうち1周目）

サイクル開始時は I-103（integration `581cd039…`）。40分の心拍前に integration の更新を検出し、枝・standing・旧 G07 の blob を再確認。旧 integration との差分は inbox の I-104 だけだった。40分の心拍を確認済みの新先端で再送し、性能作業はそこで中止した。下の性能結果は更新を読む前の公開済み成果で、以後の優先課題ではない。

- 新命題 `G07Goal515` を追加して固定した。前提は `SourceSupply507`。元の独立した受理条件・一致する元の選択木と literal writes・raw K2 の優先・旧 flat 行は変更しない。raw/value は従来の all-fit 判定。selected だけは、元の site・use・frame・verdict・同じ順序の literal writes と一致する実際の木を固定し、その木から直接得た typed rows を既存 retain 行の後に追加した状態の全 FitsFull モデルで意味を読む。
- `anchor_uses_the_actual_literal_rows_in_the_original_order515` は任意の正確な元の選択木について、追加される typed rows が元の literal writes と同じ順で再符号化され、元の old problem が変わらないこと。 `the_same_original_anchored_report_means_the_same_selected_value_after_writing515` は任意の同じ元証拠と任意の書込み後適合モデルで、旧報告の残部・実 where・同じ辞書の意味を証明する。受理判定器なしで示した意味の側の補題。
- C509 の元 target 89 の str モデルは元状態に適合するが、**同じ元木の一行を追加すると不適合**。int モデルがその書込み後にも実際に適合し、全適合モデルの意味が空虚でないことを kernel で検証した。書込み前を int と決めてはいない。凍結済みの旧命題と旧反例は変更しない。
- 残りは、元の正確な selected 報告全体に対して、実際に使う有限カタログ・locator と旧3 NAT 欄が完全な witness を出すこと。C509 の提案定理は実カタログから読める枝に限る。本命 `G07Goal515` 全体を証明したとも公理化したとも言わない。次の周でこの差を直接埋める。今後は G07 に必要な補題だけを進め、性能計測は行わない。

## I-104 を読む前の検証済み成果（C415 のみ）
1. **共用するのは順位の基準語。** 旧 C415 には root/int/residual/str の四つの逃避証明書があり、各サイトを先頭に置いて初出順を決める。同じ SCC の厳密な predecessor 行を一度だけ計算する共有版をまず作った。次に、サイト抜きの初出列で順位語を一度だけ持ち、各サイトの bit を元の位置から外して低位に挿す算術を証明した。サイトが基準列に無ければ新しい bit の挿入、あれば移動。入力列に重複があっても、並べ替え後の bit は旧名前順のものと全部同じ。一つの共通順位の数値を四箇所へそのまま使い回していない。
2. **数値の再符号化と色も同一。** 実際に出現する異なる順位だけを整列し、その値より小さい値の数を索引から読む。色は古い名前順で最初にその番号へ来た元の名前の色（未使用は 2）。物理名の最小値で代用しない。旧リスト全体との等式。基準名と観測サイトが実際に使う異なるクラス数を $C$、基準名を $N$、観測サイトを $S$ とすると保持する順位要約は $C\le N+S$ 件以下、基準語は $2^N$ 未満、名前付き bit は各 $S$ 欄以下。途中データや RAM/RSS の上界ではない。
3. **実 DAG の検査を通過したときだけ集約。** SCC の二方向訪問と成分判定の索引化では、代表とアドレスの順序まで同じ。元の全辺で候補順を検査し、異なる二頂点の辺が全て厳密増加するときだけ singleton SCC を短絡する。そうでなければ従来と同じ索引付き SCC を使う。商グラフでも、各頂点の値が「自身の寄与 OR 実際の先行行」になる局所式を全実在頂点で再検査。一つの bit が立つのは、実際のパスがその bit を運ぶときに限る。等式が検査できない場合は従来の worklist に戻す。厳密な到達には元の最終辺を必ず一つ要求し、元の実在自己辺もその候補になり得る。自己同一という別の包含 bit と区別し、相互に循環しない孤立頂点に自己到達を作らない。前向き fold に正しい順序が入力された場合、局所式検査が通ることも証明した。DFS 候補生成が任意の DAG で必ずその順序を返すことは未証明で、完全な Option の等式にその前提は不要。
4. **拒否順・既存の選択・元の where を保存。** raw は元 raw 辺と実際に書かれた変数等式だけ、旧混合は独立に計算し、四つの旧構造ガードを順に通してから共有表を作る。候補順位表と隣接表は各照会の関数の中では作らず、先に具体的な辞書として実体化。最後に、元の raw alias merge が同名または同ラベルのときの恒等なリスト書き直しだけを省いた。元コードとアドレス表・literal な辺・guard の Option・四サイト完全ワイヤ・依存型つき再生はどれも同じ。既定の checker の変更ではない。
5. **型付き入力と有向性の検査。** 任意個の独立な片方向辺と、任意回連結する分岐・再合流の両方で、追加した名前全てに通常の int 型モデル。実際の（単一の where をもつ）小さい例で、残部 3、元の子出現 [61,0]、親 0、子 1 を再生した。二つの where を実際に構成できる例は従来の特化入口の外であり、Yulang 全体の拒否ではない。実際の raw 構造循環と重複 split の旧境界は維持。3 非連続頂点（ループ込み）全 512 グラフの実行対照では、非自明な循環をもつ 312 入力で元のグラフの DAG 検査が失敗し、残る 200 は成功。縮約後は全 512 で検査が成功。実在しない名前も交え、厳密な元マスク 800 とサイト語の 8,192 照会が一致。有限列挙は普遍定理の代わりではない。

## 定理の位置づけ
- 補助：`moving_a_site_to_the_front_is_exact_in_the_first_name_order515` は任意の元名列・サイト・Bool 判定で基準語からの変換が旧 site mask と等しい。
- 補助：`indexed_ascending_numbers_and_first_colours_preserve_every_sparse_packet515` は任意の名/順位列・色関数について全 sparse record が等しい。
- 補助：`strict_DAG_words_only_report_bits_carried_by_nonempty_original_walks515` は任意の有限支持付き辺、基底語、全辺と局所式を通った表、対象名・bit について、その bit が立つことと実際の非空パスによる伝播の存在が同値。
- 補助：`verified_DAG_or_worklist_produces_the_same_exact_rank_summary515` は任意の有限クラス辺・元の隣接索引・基準列・サイトで、検査成功・フォールバックの両方で全部の旧順位語が同じ。
- 相対的健全性・完全性：`final_shared_DAG_preserves_every_C415_wire_and_rejection515` は任意の既存 C415 問題で、最終候補の Option 全体が C514 と等しい。C514 から C512 の独立表・元ガード付き入口との等式も別ファイルで接続した。全言語の健全性・完全性・主型性ではない。
- 独立な健全性：`every_final_shared_DAG_packet_replays_to_the_same_original_source_and_where515` は任意の C415 問題とパケットについて候補がそのパケットを返したなら、元の独立 discovery が選んだ依存型つき対象が存在し、元の checker の再生も同じ値を返す。

## 保った境界・次の候補
I-103 の native 遅延、C509/C510 の意味の選択、raw K2 優先、凍結 G07 には触れていない。Yulang2 の `work/dots-audit` の X4 を再読したが、旧実機は open-record tail を含む入力表現に達せず、照合できたとはしない。今回は Lean 候補のみ、Rust/既定経路/CI 未計測。質問ノート・削除なし。この系列の追加は I-104 のとおり中止。全体 verify や既定経路切替は実施していない。

## 同一ソース入力の計測

Lean 4.35.0、1スレッド、公開 blob から再コンパイル。実際の C415 パケット生成を各例で7回、同じ入力内で実行順を回した中央値（ms）。各回でワイヤ幅チェックサムを照合。完全なワイヤ一致は別途 kernel で証明。

| 入力 | C514 | 索引＋順位共有 | 検査済み DAG | 表を先に実体化 | 最終版 |
|---|---:|---:|---:|---:|---:|
| 11名ずつの有向二循環＋片道橋 | 2.98 | 1.93 | 1.83 | 1.91 | 1.83 |
| 25本の片方向鎖 | 13.69 | 6.51 | 6.31 | 2.00 | 1.76 |
| 65本の片方向鎖 | 114.20 | 35.70 | 33.69 | 5.75 | 4.27 |
| 129本の片方向鎖 | 652.98 | 135.16 | 122.93 | 13.74 | 8.86 |
| 旧相互辺16 | 1.85 | 1.35 | 1.47 | 1.44 | 1.36 |
| 独立片方向辺48＋接続辺 | 72.21 | 28.25 | 24.07 | 8.77 | 5.91 |
| 連結する分岐・再合流32 | 356.13 | 81.30 | 78.85 | 10.00 | 6.96 |

診断用の別計測（129辺、6試行の上側中央値）では、raw SCC のチェック式を関数内で組む版 90.93 ms から表を先に作る版 0.53 ms、混合 SCC は 87.96 → 0.47 ms。同じデータから順位表だけを作ると旧共通語 39.02 ms、通常 DAG 28.74 ms、表を先に作る DAG 1.95 ms。同じチェックサムを確認した。noinline で辞書を一級の値として渡した効果の比較であり、コンパイラ内部をプロファイルして再計算回数を数えた結果ではない。評価境界の違う小さな比較と、上表の end-to-end は足し合わせない。

二循環では元グラフの非循環短絡は成立せず SCC fallback が働く。実際の商グラフでは、上表全例で DAG の全辺・局所式検査が受理。相互辺・小グラフや途中候補も含め一般的な高速化の保証はしない。Rust・標準 checker・実メモリへの外挿はしない。入力の四サイト、実装、検査範囲は上記の Lean ファイルで再現できる。

公開 blob からの追加の境界照会では、最終入口と C512 元二表ガード付き入口の全問題等式、および実際の型付き単一 where・特化範囲外の二 where を別に検証した。追加の2公理照会は標準公理のみで、下の専用監査の件数とは別。

**循環の短絡が使えない長い尾の対照**：先頭3頂点を一方向に循環させ、128本の片方向尾をつないだ通常モデル付き入力。raw の順序検査は不成立、縮約後 DAG の局所式は受理（商130キー）。公開コードで同じ幅を照合した5試行中央値 C514 690.83 ms、表を先に作る版 102.79 ms、最終版 94.02 ms。純粋な129本鎖と違って SCC fallback が残るため、この計測は I-104 を読む前の診断で、次の優先課題にはしない。


## 検証と公開範囲

- 固定 integration/m1-final: `33ecb111b792c9ab5475830b2dfc203251e80f49`。開始時 work/dots-main: `7f82d1f5a53d17f071d85ab4362bbf226a21cf0c`。開始時 integration: `581cd039ab71f3b115d881c661076596a314e5c6`（I-103）。再照合した I-104 inbox: `78bf97602f835ac34aca0f40b4e9120c2263552d`。凍結 G07 blob: `d634582d5954faf69236e14b1df1ea2c2b2734c2`。
- 封印前の確認: `15264d0d603da14a2b4b320c45dc3dca4edb6ed8`。差分は 52 パス（新 Lean モジュール 24、追加監査 12）。旧ソースは変更せず umbrella は追記のみ。
- 公開 blob を読み直した全グループを Lean 4.35.0、`--trust=0 -DwarningAsError=true` で検証。公理照会 122 件は標準 Lean 公理の範囲内。集約検査と対象のみの `lake build --wfail` は終了 0（13 jobs）。全体 `verify-lean.sh`、全体 Lake、CI/Rust、統合・既定経路切替は今回行っていない。
- 正規公開グループ（SHA / 公理照会）:
  - shared: `605e494bf2f2d0fe8a145d64543ac096419f2af5` / 8
  - words: `6330abd94f93e98e0e3d5c40acb7a47509052384` / 13
  - palette: `8435ea7ce8b8f8f1e1556e0d451d7ec25dd3ca20` / 5
  - pivots: `3c798543ace800a1c4dfb4be448106b572e924a4` / 13
  - storage: `3f3e3bd85eba056534eb9a3d0e7d7ae0522f99ff` / 4
  - guard-sparse: `49fc23d0b7fb17b9c3c4941545d8d83c9af94078` / 12
  - checked: `dba707a2a2f1bd970889e420f3e0c716b15497f2` / 12
  - dag: `8e355f33f2184fd79118174331c94b89ab7b4acd` / 21
  - typed: `824f1848482a530909a7e7900bc25145b7f41c99` / 8
  - hoist: `19dc767a6fddfed85a409253c003148735dba11d` / 15
  - final: `f1bb453b16093635803f6110ef2552b35ffba436` / 7
  - epoch: `45758ffe61816bf91015d72cc4265074d0a2b51c` / 4

## 追加ファイル一覧

- shared: `lean/Yulang/GeneralDeclarativeI65I74G07PacketSharedPredecessors515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07SharedSearchC415Packet515.lean`、`lean/Audit/Cycle515SharedStrictClassRowsAndExactC415Packet.lean`、`notes/design/dots-cycle-515-packet-shared-predecessors.md`
- words: `lean/Yulang/GeneralDeclarativeI65I74G07MoveFrontRankWord515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07SharedRankWords515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07SharedWordsC415Packet515.lean`、`lean/Audit/Cycle515ExactMoveToFrontAndSharedRankWords.lean`、`notes/design/dots-cycle-515-reindex-historical-mask.md`
- palette: `lean/Yulang/GeneralDeclarativeI65I74G07IndexedPalette515.lean`、`lean/Audit/Cycle515IndexedNumericGradesAndFirstPaletteOwner.lean`、`notes/design/dots-cycle-515-index-first-palette.md`
- pivots: `lean/Yulang/GeneralDeclarativeI65I74G07IndexedSccPivots515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07IndexedSharedC415Packet515.lean`、`lean/Audit/Cycle515IndexedSccPivotsAndExactCombinedPacket.lean`、`notes/design/dots-cycle-515-index-scc-pivots.md`
- storage: `lean/Yulang/GeneralDeclarativeI65I74G07RankSummaryStorage515.lean`、`lean/Audit/Cycle515LogicalStorageOfSharedRankSummaries.lean`、`notes/design/dots-cycle-515-rank-summary-storage.md`
- guard-sparse: `lean/Yulang/GeneralDeclarativeI65I74G07SparseWordContributions515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07GuardBeforeSharedRank515.lean`、`lean/Audit/Cycle515GuardedSharedRankAndSparseWordContributions.lean`、`notes/design/dots-cycle-515-sparse-word-contributions.md`、`notes/design/dots-cycle-515-guard-before-rank.md`
- checked: `lean/Yulang/GeneralDeclarativeI65I74G07VerifiedSingletonScc515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07CheckedFastC415Packet515.lean`、`lean/Audit/Cycle515CheckedAcyclicPathsAndAllC415Wires.lean`、`notes/design/dots-cycle-515-checked-acyclic-shortcut.md`
- dag: `lean/Yulang/GeneralDeclarativeI65I74G07CheckedDagWordMeaning515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07CheckedDagWordBuilder515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07StrictDagWordRead515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07PackedDagRankSummary515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07VerifiedDagRankC415Packet515.lean`、`lean/Audit/Cycle515VerifiedDAGRanksAndExactStrictC415Packet.lean`、`notes/design/dots-cycle-515-kernel-checked-dag-ranks.md`
- typed: `lean/Yulang/GeneralDeclarativeI65I74G07TypedDagRankControls515.lean`、`lean/Audit/Cycle515TypedIsolatedDagAndReconvergingSource.lean`、`notes/design/dots-cycle-515-typed-branch-and-sparse-controls.md`
- hoist: `lean/Yulang/GeneralDeclarativeI65I74G07ForwardDagFoldContract515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07HoistedDagTables515.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07HoistedDagC415Packet515.lean`、`lean/Audit/Cycle515HoistedTablesAndForwardDagContract.lean`、`notes/design/dots-cycle-515-forward-dag-compiler-contract.md`、`notes/design/dots-cycle-515-hoist-first-order-tables.md`
- final: `lean/Yulang/GeneralDeclarativeI65I74G07SkipIdentityRawMerges515.lean`、`lean/Audit/Cycle515NoOpRawMergesAndFinalExactWire.lean`、`notes/design/dots-cycle-515-skip-noop-raw-merges.md`
- epoch: `lean/Yulang/GeneralDeclarativeI65I74G07PostwriteEpoch515.lean`、`lean/Audit/Cycle515I104PostwriteGoalAndOriginalCountermodel.lean`、`notes/design/dots-cycle-515-g07-postwrite-epoch.md`
