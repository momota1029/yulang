# bluster を使っていた人のための索引

[R の bluster](https://bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf)
で行っていた操作から、Yulang の関数を引く。最初に読むなら、[座標表から群を作る](walktrap.md)、
[群の境目を調べる](clusters.md)、[再抽出して比較する](stability.md)の順に進むとよい。

Yulang の表では **行が観測、列が項目**。各関数の返り値から所属を取り出して
次の関数に渡す。通常の群番号と頂点番号は 0 から始まる。
次は同じ 6 地点について、近傍から作った分割と階層的な分割を比較する例である。

```yulang
use std::bioc::walktrap::*
use std::bioc::bluster::*
use std::stats::cluster::*

my x = [[0.0],[0.4],[1.0],[4.0],[5.2],[5.3]]
my a = (x.snn_clusters 2).membership
my b = cut_tree 2 (hclust_ward x)
say a
say b
say: [a,b].compare_clusterings
```

```text
[0, 0, 0, 1, 1, 1]
[0, 0, 0, 1, 1, 1]
[[1.0, 1.0], [1.0, 1.0]]
```

この例では 2 通りの方法が同じ分割を選んだので、調整 Rand 指数は 1 になる。

## 分け方を選ぶ

R で `clusterRows` に渡す設定ごとに代表的な入口を一つ示す。
同じ目的の計算でも初期値、停止条件、乱数、同点の処理は異なることがある。

| R の設定 | Yulang の関数 | 使い分け |
| --- | --- | --- |
| `KNNGraphParam` | `std::bioc::walktrap::knn_clusters` | [無向の近傍グラフ](walktrap.md)で 4 歩進む |
| `SNNGraphParam` | `std::bioc::walktrap::snn_clusters` | 共有近傍を順位で重み付け。`snn_clusters_by` で件数・Jaccard 係数も使える |
| `NNGraphParam` | `std::bioc::walktrap::walktrap` | [グラフ](neighbors.md)と分割を別々に選べる。`louvain` も使用可能 |
| `HclustParam` | `std::stats::cluster::hclust_complete` | [凝集法](../stats/clustering.md)の例。木を `cut_tree` か `cut_height` で切る |
| `AgnesParam` | `std::stats::cluster::hclust_average` | 群平均法の例。単連結、完全連結、重み付き、Ward 法にも専用関数がある |
| `DianaParam` | `std::stats::cluster::diana` | [分割法](../stats/clustering.md)。`diana_groups` で指定した群数まで計算する |
| `KmeansParam` | `std::stats::multivariate::kmeans` | Lloyd 法。`kmeans_pp` または明示した初期中心から始める |
| `MbkmeansParam` | `std::bioc::minibatch::minibatch_kmeans` | [ミニバッチ](minibatch.md)単位で更新。状態を保持して再開できる |
| `PamParam` | `std::stats::medoids::pam` | [PAM](../stats/medoids.md) で実際の行を代表に選ぶ |
| `ClaraParam` | `std::stats::medoids::clara` | [CLARA](../stats/medoids.md) で標本から代表を選び全行で評価する |
| `DbscanParam` | `std::stats::cluster::dbscan` | [半径と最小点数](../stats/clustering.md)で分ける。雑音のラベルは `-1` |
| `AffinityParam` | `std::bioc::affinity::affinity_propagation` | [アフィニティ伝播](affinity.md)。代表が得られなければ `fit` は `nil` |
| `SomParam` | `std::bioc::som::batch_som` | [自己組織化マップ](som.md)。長方形と六角形の格子、一括更新と逐次更新 |
| `DmmParam` | `std::bioc::dmm::select_dmm` | [件数の混合モデル](dmm.md)。既定は BIC。R 既定のラプラス近似とは多群で計算が異なる |
| `TwoStepParam` | `std::bioc::ensemble::two_step_clusters` | [二段階](ensemble.md)で分ける二つの関数を渡す。第 2 段は群の重心を対象とする |

## グラフ、診断、分割の比較

| R の関数 | Yulang の関数 | 使い分け |
| --- | --- | --- |
| `makeKNNGraph` | `std::bioc::graphs::make_knn_graph` | 無向。向きを残すには `make_directed_knn_graph` |
| `makeSNNGraph` | `std::bioc::graphs::make_snn_graph` | 順位を使う。`make_snn_graph_by` で重みを指定 |
| `neighborsToKNNGraph` | `std::bioc::graphs::knn_graph` | 既知の近傍番号から作る。半径検索で件数が異なる場合も使える |
| `neighborsToSNNGraph` | `std::bioc::graphs::snn_graph` | 各行の近傍数をそろえる。`snn_graph_by` で重みを指定 |
| `mergeCommunities` | `std::bioc::communities::merge_communities` | 得点が下がっても指定の群数まで結合する。[停止条件](clusters.md#解像度を選ぶ)に注意 |
| `pairwiseModularity` | `std::bioc::bluster::pairwise_modularity` | 実測値、期待値、得点への寄与、比をまとめて返す |
| `approxSilhouette` | `std::bioc::bluster::approx_silhouette` | 群の中心と群内の広がりを使った近似。全点間の距離を使う場合は `silhouette_samples` |
| `clusterRMSD` | `std::bioc::bluster::cluster_rmsd` | 二乗和が欲しい場合は `cluster_sums_of_squares` |
| `neighborPurity` | `std::bioc::bluster::neighbor_purity` | 近傍の群の比率を調べる。重みを指定する場合や半径を指定する場合にも対応 |
| `linkClustersMatrix` | `std::bioc::bluster::link_clusters` | 二つの分割で群の組ごとの件数と重みを疎行列にする |
| `linkClusters` | `std::bioc::ensemble::link_clusterings` | 複数の分割を[一つのグラフ](ensemble.md)で結ぶ |
| `nestedClusters` | `std::bioc::bluster::nested_clusters` | 群の包含と対応を調べる |
| `pairwiseRand` | `std::bioc::bluster::pairwise_rand` | 群の組ごとの Rand 指数の内訳。未調整版は `unadjusted_pairwise_rand` |
| `compareClusterings` | `std::bioc::bluster::compare_clusterings` | 全組の調整 Rand 指数。`compare_clusterings_by` で別の比較関数も使える |
| `clusterSweep` | `std::bioc::stability::cluster_sweep` | 条件の列と分割関数を渡す |
| `bootstrapStability` | `std::bioc::stability::bootstrap_stability` | 群の組ごとの安定性と使えた回数。`bootstrap_agreement` で各回の全体の指数も求められる |

## R のオブジェクト操作

| R の公開名 | 同名の仕組み | Yulang での扱い |
| --- | --- | --- |
| `clusterRows` | — | 各手法の関数やメソッドを直接呼ぶ。条件の比較には分割関数を渡す |
| `centers` | — | 設定に保存された群数は通常の引数として扱う |
| `centers<-` | — | 新しい群数を関数に渡し、別の結果を得る |
| `show` | — | 表示に対応する値は `say` と `Display` を使う。R の書式とは異なる |
| `updateObject` | — | 旧版の S4 オブジェクトの更新は扱わない |
| `.defaultScalarArguments` | — | R の設定クラス拡張用 |
| `.extractScalarArguments` | — | R の設定クラス拡張用 |
| `.showScalarArguments` | — | R の設定クラス拡張用 |

[公開名の検査](../../tools/bioc/check_bluster.py)では 1.16.0 の名前空間および
[1.24.1](https://bioconductor.org/packages/release/bioc/html/bluster.html) の
`NAMESPACE` から、英字で始まる 36 名と `.` に小文字が続く 3 名を照合した。
関数や設定に対応する入口が 31 行、R のオブジェクト操作が 8 行ある。
S4 のクラス宣言や `[[` などの演算子は集計外。
数値を比べた入力、境界の扱い、結果が異なった例は[検査記録](../../notes/verification/2026-12-27-bioc-clusters.md)を参照。
