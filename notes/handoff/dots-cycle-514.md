# Yulang C514 | 実際の強連結成分と、要る場所だけの構造・順位計算

## 今回確かめたこと

1. **元の有向境界の非空経路をそのまま読む。** 字面にある辺を隣接表にし、既存の有限 worklist を前進・逆向きに使う。人工的な開始頂点と本物の名前を分けたため、自己到達が無条件で成立することはない。長い一方向の循環も強連結成分にまとめ、同じ成分の名前を同じ代表にした。異なる成分に片道だけ届く場合は向きと終端の非循環を維持する。元 raw 境界と旧混合境界は別系統のまま。
2. **探索対象の型を確認した。** 元の整数フィールドに接続する二つの片方向循環と一方向橋、および循環のない片方向鎖について、任意の長さで通常型モデルを Lean で示した。実際に構築した一つの where を持つ C415 例で、残部 3、元の出現 [61,0]、親 0・子 1 を再生した。11 名ずつの二つの循環と終端一つの例では、旧方式で 23 成分キーだったところが実際には 3 成分、非空の到達先は計 5。別の試験では 25 本の片方向鎖の 26 成分は一つも減らない。
3. **構造探索は当該サイトだけでよい。** 元 raw は要求の開始点から実際に書かれた子を訪ねる。旧混合順位では同じ境界データを共有し、ワイヤに要る四つのサイトだけを読む。元の name order、マスク、最初に出た色、各サイトの出力が同じことを証明した。深い構造そのものの対照では、任意の深さの型付き入れ子記録で小さい層を全て訪れ、元に戻らない。別途、正則型の通常モデルを保ったまま、実際の raw 循環が立つ例も作った。
4. **順位は同じ成分ごとに一度。** 旧順位の predecessor bit はターゲットの成分で一定。名前の列を残したまま、成分ごとのマスクを再利用する。全到達行を先に保持する索引版と、必要なマスクだけ逆向きに探索して全行を保持しない版を比較した。後者の一検索で返る visited リストは実在クラス K に対して K+1 以下（人工開始点込み）、名前 N 個の各歴史的マスクは $2^N$ 未満。全プロセスの RSS、割当て、総バイト数についての主張ではない。
5. **C415 の全 Option と where を保つ。** 新しい前処理は最終再生の前から既存の準備済みパケットと等しい。したがって全ての既存 C415 問題で、ワイヤと拒否が元のガード付き版と同じ。最終版では子を所有者クラス別に索引し、訪問済みも索引にした。子と訪問の順序は元のリストと同じ。出力したワイヤを元の検証器に渡すと、元の独立な where 付きオブジェクトを返す。元の raw 形循環・重複 split の拒否も維持した。再生の重複を省いたのは別の実験候補だけで、既定の検査器やガードの変更ではない。健全性・完全性はこの既存入口に対する同値であり、Yulang 全体の完備性や主型性を主張しない。

## 同じ入力での測定

Lean 4.35.0、1 スレッド、同一入力で順序を回した5試行の中央値。実際にワイヤの生成を行い、各計測で署名幅の照合もした（ワイヤ全体の等しさは別に証明）。

- **二つの11名循環を片方向につないだ型付き例**：C513 約 1.476 秒 → C514 の到達行を索引にした版 4.22 ms、全行を持たない版 3.56 ms。元の履歴名 27 個でもマスクを計算する成分は 7 個。
- **25本の片方向鎖**：C513 約 3.386 秒 → C514 の索引版 17.06 ms、全行を持たない版 16.89 ms。圧縮で成分数が減らない例でも、同一の判定と出力を確認。
- **大きい片方向鎖の比較**：129本では C514 の索引版約 713 ms、全行を持たない版約 899 ms（各3試行）。後者は一様に速くはない。この大きさには C513 との同条件対照なし。
- **深さ32の型付き入れ子記録の raw 構造判定だけ**：旧ペア表約 1.52 秒 → 1サイト worklist 約 1.93 ms。C415全生成や Rust の性能ではない。
- 元のYulang2監査の X4 は open-record tail の入力表現に到達できず、今回も旧実機との一致を主張しない。固定した C415 Lean ソース・オブジェクトからの比較であり、Rust/CI/既定経路は未実施。

- **最終版を旧 C513 と直接比較。** 同じ条件で二つの11名循環は 1.507 秒 → 4.85 ms、25本の片方向鎖は 3.430 秒 → 14.94 ms。相互辺の従来例（16本）では 91.76 ms → 1.81 ms。最終版と各段階の計測はそれぞれの同一試験内で比べた。深さ1,024の別の raw 構造試験では、所有者索引のある両版で訪問済み計算だけを変え、約 122 → 9.58 ms だった。いずれも候補の Lean 計測で、Rust や既定経路の結果ではない。


- **正規読戻しでの再試行。** 公開 blob から再ビルドした候補の同じ試験で、二循環は 1.538 秒 → 3.86 ms、25本の片方向鎖は 3.505 秒 → 17.56 ms、旧相互16辺は 92.50 → 2.21 ms。各試行でワイヤ幅のチェックサムを確認した。
- **小さい非対称グラフの全列挙。** 3 個の非連続番号に取り得るループ込みの全 512 有向グラフを、プール外の番号も一つ足して比較。旧有限閉包・新成分表・索引・逆向き worklist の 8,192 ペア照会と、訪問順まで比較した 2,048 回が全て一致した。実行試験は普遍定理の代わりではない。

- **別ファイルから最終入口を確認。** 全問題で最終候補と旧 C512 両表ガード付きパケットが等しいことを通しで再導出。二つの型付き例は受理され、実際に作れる二つの where を持つ例は従来の特化入口の外だった（言語全体での拒否ではない）。元 raw 循環・重複 split の境界も存続。これら別検査の5公理照会は標準 Lean 公理のみ。新規29モジュールは最後の入口から全て到達し、新規監査に Audit 同士の import はない。

## 引き継ぎ

I-103 のネイティブ待ち、元 raw 優先、凍結 G07 と C509/C510 の意味の選択に手を入れていない。削除なし・質問ノートなし。次は、(1) 四サイトの逆向きマスク計算をどこまで共有できるか（訪問集合の共有は候補だが、各サイトを先頭にする元の名前順が違うので、数値マスクや順位をそのまま使い回せない）、(2) どの入力で索引版と必要時版が得か、(3) 実際の既定呼び出しとの接点・実メモリは別の試験で何が測れるか。使用枠は不明。

## 主な定理と範囲

- 補助：`indexed_worklist_preserves_every_strict_original_directed_query514`。任意の有限名リスト・辺リストで全辺の両端が有限名に入るなら、全ての開始・終点で索引付き worklist は旧非空閉包と等しい。
- 補助：`full_scc_label_equality_is_exactly_the_original_strong_component514`。同じ有限支持仮定のもとで、任意の二名のラベル等号は、元で同名か、元グラフで双方向に非空経路があることと同値。ラベル自身から新しい辺は発生しない。
- 補助：`a_single_backward_quotient_worklist_reads_the_original_strict_predecessors514`。任意の同じ元有限支持付きグラフと二名で、終点のクラスから逆向きに訪れた名の検査は元の厳密な前駆ビットに等しい。
- 補助：`caching_exact_rank_values_preserves_the_complete_ordered_sparse_candidate514`。任意の実在名リスト（重複も可）、順位関数、色関数に対し、順位計算を保存しても元の全順序つき疎な証明書と等しい。
- 補助：`indexed_visited_membership_preserves_the_full_ordered_worklist_result514`。任意の遷移、容量、seen/pending リストを取り、入力索引が seen に一致すれば、終了時のリストは要素順ごと既存の worklist と同一。
- 相対的な健全性と完全性：`the_no_global_reach_cache_producer_keeps_every_packet_and_rejection514`、`indexed_visited_and_reached_only_preserve_all_wires_and_rejections514`。全ての既存 C415 Problem で Option ワイヤ全体が従来の実験版と等しいため、既存入口が受理・拒否する範囲に対して完全である。
- 独立な健全性：`every_final_visited_index_emission_replays_to_the_same_original_where514`。任意の既存 C415 Problem と出たパケットについて、元の独立な発見で選ばれた対象が存在し、元の再生は同じ依存型つき対象を返す。言語全体の新しい意味規則や主型性ではない。


## 検証と公開範囲

- 固定 integration/m1-final: `581cd039ab71f3b115d881c661076596a314e5c6`。開始時 work/dots-main: `6e62d1be71342b3bf4edd2cea7dfc4a0df9f477c`。I-103 inbox: `77e18978b7bb48194bdd1cf55f293d7849777001`。凍結 G07 blob: `d634582d5954faf69236e14b1df1ea2c2b2734c2`。
- 封印前の確認: `68a1386ee2b5753bafa42322eb965df3878f1fa5`。差分は 57 パス（新 Lean モジュール 29、追加監査 13）。旧ソースは変更せず umbrella は追記のみ。
- 公開 blob を読み直した全グループを Lean 4.35.0、`--trust=0 -DwarningAsError=true` で検証。公理照会 117 件は標準 Lean 公理の範囲内。集約検査と対象のみの `lake build --wfail` は終了 0（14 jobs）。全体 `verify-lean.sh`、全体 Lake、CI/Rust、統合・既定経路切替は今回行っていない。
- 正規公開グループ（SHA / 公理照会）:
  - worklist: `07b08315aa3d223f331b21ddde4b7408da2a2fc0` / 6
  - scc: `cddc9a5aca24b53d2414d79489f3b1144e691ed3` / 13
  - packet: `0f963aa9346288c54eeb9bf946afb5a2f9e9351f` / 13
  - typed: `861ea5eedb2f89c38121ce7279829f43c3d760f6` / 7
  - shape: `e90ab4b8c31a19a29920b654d701085ba9b94cb5` / 11
  - fused: `7bbcec78c3ce931c06d112c08c54ee246c93850b` / 6
  - rank: `a2e749853f64d8e2f1b899b3995dd105513788f7` / 10
  - indexed: `9b3051d0017d403ddc80eada7412e2f93b3600b5` / 10
  - demand: `1aca5ebb404a2b10274c039aae305e7b99af287e` / 9
  - bounds: `df20b2b756a58afdae0dbee0a978f462b395a904` / 4
  - deep: `41ee1e7a18dbb4b9a5558b24cd3ca9a24ec56ad4` / 6
  - owners: `3ea2dcaf2a8e8e589c78a8bd11c5d0e43c4d6f7f` / 7
  - fast: `4d3f75c2e10773cf2385c881e694b79ca0efdc4e` / 15

## 追加ファイル一覧

- worklist: `lean/Yulang/GeneralDeclarativeI65I74G07DirectedWorklistData514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07DirectedAdjacencyIndex514.lean`、`lean/Audit/Cycle514ExactSingleSourceDirectedWorklist.lean`、`notes/design/dots-cycle-514-single-source-directed-worklist.md`
- scc: `lean/Yulang/GeneralDeclarativeI65I74G07ExactClassPartition514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07ExactSCCWorklist514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FullSccStrictQuotient514.lean`、`lean/Audit/Cycle514ExactOriginalStrongComponents.lean`、`notes/design/dots-cycle-514-exact-scc-and-strict-quotient.md`
- packet: `lean/Yulang/GeneralDeclarativeI65I74G07DirectSccRawAliasSeeds514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07CachedStrictReachRows514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FullSccC415Packet514.lean`、`lean/Audit/Cycle514FullSccC415PacketEquivalence.lean`、`notes/design/dots-cycle-514-quotient-row-cache.md`
- typed: `lean/Yulang/GeneralDeclarativeI65I74G07TypedDirectedFamilies514.lean`、`lean/Audit/Cycle514AuthoredDirectedRingsAndOneWayChain.lean`、`notes/design/dots-cycle-514-asymmetric-typed-source.md`
- shape: `lean/Yulang/GeneralDeclarativeI65I74G07StrictSuccessorWorklist514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07LiteralStructuralSuccessors514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07SingleSiteHistoricalRank514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07DirectStructuralC415Packet514.lean`、`lean/Audit/Cycle514DirectStructuralWorklistsAndOriginalPacket.lean`、`notes/design/dots-cycle-514-direct-structural-worklists.md`
- fused: `lean/Yulang/GeneralDeclarativeI65I74G07FusedStructuralC415Packet514.lean`、`lean/Audit/Cycle514ExactFusedStructuralWorklistCandidate.lean`、`notes/design/dots-cycle-514-fused-site-worklist-guard.md`
- rank: `lean/Yulang/GeneralDeclarativeI65I74G07RankValueCache514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07ClassRankMemo514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07MemoizedRankC415Packet514.lean`、`lean/Audit/Cycle514OneExactHistoricalRankMaskPerActualComponent.lean`、`notes/design/dots-cycle-514-cache-exact-rank-values.md`
- indexed: `lean/Yulang/GeneralDeclarativeI65I74G07ExactFiniteAssocIndex514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07IndexedRankC415Packet514.lean`、`lean/Audit/Cycle514IndexedExactRankAndAliasObservations.lean`、`notes/design/dots-cycle-514-indexed-label-and-reach-reads.md`
- demand: `lean/Yulang/GeneralDeclarativeI65I74G07OnDemandReverseSccRank514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07RankOnDemandHistoricalEscape514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07OnDemandC415Packet514.lean`、`lean/Audit/Cycle514OnDemandPredecessorRanksAndOriginalReplay.lean`、`notes/design/dots-cycle-514-no-global-directed-reach-cache.md`
- bounds: `lean/Yulang/GeneralDeclarativeI65I74G07DirectedWorklistFootprint514.lean`、`lean/Audit/Cycle514StrictVisitedNamesAndLogicalRankFootprint.lean`、`notes/design/dots-cycle-514-worklist-and-mask-storage-scope.md`
- deep: `lean/Yulang/GeneralDeclarativeI65I74G07TypedDeepStructuralControl514.lean`、`lean/Audit/Cycle514DeepTypedRawStructureAndGenuineRegularCycle.lean`、`notes/design/dots-cycle-514-typed-deep-structural-control.md`
- owners: `lean/Yulang/GeneralDeclarativeI65I74G07ShapeOwnerIndex514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07IndexedShapeC415Packet514.lean`、`lean/Audit/Cycle514IndexedExactShapeOwnerOrderAndWire.lean`、`notes/design/dots-cycle-514-indexed-shape-owners.md`
- fast: `lean/Yulang/GeneralDeclarativeI65I74G07IndexedVisitedWorklist514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07ReachedOnlyRawShapes514.lean`、`lean/Yulang/GeneralDeclarativeI65I74G07FastIndexedWorklistC415Packet514.lean`、`lean/Audit/Cycle514IndexedVisitedAndReachedOnlyExactWorklists.lean`、`notes/design/dots-cycle-514-indexed-visited-worklist.md`
