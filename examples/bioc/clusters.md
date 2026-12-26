# 近傍グラフから群を見つける

朝と夕方の通行人数を集計するために、観測地点を位置の近いもの同士でまとめたい。
[6 地点の例](clusters.yu)では、各地点から近い 2 地点を結び、
グラフを分割し、得られた群を ID で測定表に書き戻す。
[18 地点の作図例](../yumark_statistics/pcatools_clusters.yu)では、
通行量の主成分得点を座標に使い、分け方を変えたときに所属が変わる地点を調べる。

| 目的 | モジュール | 使い方 |
| --- | --- | --- |
| 座標を行に並べて近傍を調べる | [`std::bioc::neighbors`](neighbors.md) | `index = points.kd_index` |
| 各点を近い 2 点と結ぶ | [`std::bioc::graphs`](neighbors.md#近傍をグラフにする) | `graph = index.make_knn_graph 2` |
| 群を求める | `std::bioc::communities` | `groups = graph.louvain` |
| 数歩先の到達確率が近い群をまとめる | [`std::bioc::walktrap`](walktrap.md) | `groups = graph.walktrap` |
| 群の境目を調べる | `std::bioc::bluster` | `index.approx_silhouette groups.membership` |
| ID で群の番号を付ける | [`std::bioc`](annotations.md) | `readings.annotate_samples (groups.community_table ids)` |
| 群ごとの合計を求める | [`std::bioc::views`](annotations.md#注釈の値で測定をまとめる) | `tagged.sum_samples_by 1` |
| 群を重ねて描く | `std::mark::clusters` | `fit.cluster_map 0 1 graph groups.membership` |

[実行結果](clusters.yu)

```text
[0, 0, 0, 1, 1, 1]
0.5
[0, 0]
[1.0, 1.0]
[[id, size], [1, 3], [0, 3]]
[[3.0, 12.0], [24.0, 3.0]]
[0, 1]
[[4.0, 1.0], [1.0, 8.0]]
```

座標の行は `a, b, c, d, e, f` の順で、最初の 3 地点が群 0、残りが群 1 に入る。
測定表の列は `e` から始まるので、注釈から集計したときは群 1 が先に来る。
最後の 2 行では、先に列を `align_samples ids` で並べ直し、疎行列の列位置に合わせて群番号を渡した。
朝の平均は群 0 が 4、群 1 が 1 になる。

座標では **観測が行**、測定表では **観測が列** になる。
`cluster_annotations ids labels` は、どの方法で求めた群でも `id` と `cluster` の注釈表にする。
`community_table` は `community_result` の `membership` を使う。ID は一意で空文字を含まないものを使う。
`cluster_groups labels` は任意の整数ラベルを初出順に並べた `levels`、各点の 0 始まりの
群番号 `codes`、群ごとの件数 `sizes` を返す。負の整数も一つの群として扱う。

## 連結成分と群の違い

二つの三角形を 1 辺でつなぎ、孤立点を一つ加える。すべての辺の重みは 1 である。

```yulang
use std::bioc::graphs::*
use std::bioc::communities::*
use std::bioc::sparse::*

my g = knn_graph [[1,2],[0,2],[0,1,3],[4,5],[3,5],[3,4],[]]
say g.weak_components.sizes
my fits = g.louvain_sweep [0.0,1.0,7.0]
say: fits.map: \f -> f.sizes
my result = fits[1]
say result.membership
say: (g.cluster_graph result.membership).realize
say: (g.merge_communities 2 result.membership).sizes
```

```text
[6, 1]
[[6, 1], [3, 3, 1], [1, 1, 1, 1, 1, 1, 1]]
[0, 0, 0, 1, 1, 1, 2]
[[6.0, 1.0, 0.0], [1.0, 6.0, 0.0], [0.0, 0.0, 0.0]]
[4, 3]
```

`GraphCommunities` の `weak_components` は辺の向きを無視し、たどって行ける頂点をまとめる。
`membership` と `sizes` を返し、孤立点も残す。それ以外のグラフ操作は重みが非負で
両方向の値が一致する正方の [`compressed_matrix`](sparse.md) を受け取る。
`cluster_graph` は同じ群に属する行と列を合算する。対角の 6 は三角形の 3 辺を両方向に数えた値である。

### 解像度を選ぶ

- `g.louvain` は解像度 1 の [Louvain 法](https://arxiv.org/abs/0803.0476)。
  `g.louvain_at r` は有限で非負の解像度 `r` を指定する。`louvain_sweep` は検査と最初の集計を
  共有し、指定した順に独立の分割を返す。解像度を上げると大きな群ほど不利になる。
- `community_result` の `membership` と `sizes` は最後の分割、`score` はそのモジュラリティ、
  `resolution` は解像度を表す。`levels` と `scores` は各頂点が独立した初期状態から始まり、
  改善した段階だけを含む。各段階の番号も得点も元のグラフに対するもの。
- `g.modularity labels` と `g.modularity_at r labels` は手元の分割を評価する。
  すべての要素の和を `M`、群内の和を `I`、群 `c` の列和の合計を `D[c]` とすると、
  得点は `I / M − r Σ (D[c] / M)²`。辺がなければ 0 とする。
  対角要素は列和に一度入る。重みを共通の正数で割ってから計算し、正の辺が 0 に丸まる場合は中止する。
- `g.merge_communities count labels` と `g.merge_communities_at r count labels` は、
  得点の変化が最大の 2 群を順に合わせて `count` 群にする。範囲は 1 から元の群数まで。
  元の群は分割しない。得点が下がる場合や孤立点だけの場合も指定数まで進める。
  結果は `membership`、`sizes`、`score` を持つ。

頂点を入力順に訪ね、現在の群と隣接する群を候補にする。正規化した移動の評価値の差が
`1e-14` 以下なら先の候補を保ち、現在の群を最初に試す。一巡後の得点が上がったときだけ採用する。
得られた群を一つずつ頂点に縮めて同じ操作を繰り返す。
頂点の並べ方で結果は変わり得る。最適解や各群の連結性は保証しない。
[igraph の実装](https://r.igraph.org/reference/cluster_louvain.html)とは頂点を訪ねる順序が異なる。

## 境目の点を調べる

```yulang
use std::bioc::neighbors::*
use std::bioc::bluster::*

my x = [[0.0],[1.0],[2.0],[5.0],[6.0],[8.0]]
my labels = [4,4,4,1,1,5]
my ref = x.kd_index
my summary = ref.cluster_summary labels
say summary.centers
say summary.rmsd[2]
my s = ref.approx_silhouette labels
say s.other
my p = ref.neighbor_purity 2 labels
say p.radius
say p.counts
say p.maximum
say: (ref.unweighted_purity 2 labels).maximum
say: (s.cluster_quality p).different
```

```text
[[1.0], [5.5], [8.0]]
nil
[1, 1, 1, 5, 5, 1]
2.0
[3, 3, 3, 2, 3, 2]
[4, 4, 4, 1, 1, 5]
[4, 4, 4, 1, 1, 1]
[0, 0, 0]
```

`ClusterDiagnostics` では点を行に置く。配列、リスト、疎行列、遅延行列、近傍の索引を使える。
索引を渡した場合は、索引に格納された座標のユークリッド距離を使う。
余弦距離用の索引には長さを 1 にそろえた座標が入っている。

- `cluster_summary` は `levels`、`sizes`、群ごとの重心 `centers` と `rmsd` を返す。
  `cluster_sums_of_squares` は各点から自群の重心への距離の二乗和。`cluster_rmsd` はこれを
  群の件数から 1 を引いた数で割り、平方根を取ったもの。1 点だけなら二乗和は 0、RMSD は `nil`。
- `approx_silhouette` は各点から群の全点までの距離の二乗平均平方根を重心と分散から求める。
  観測どうしの距離表は作らない。2 群以上が必要。`cluster_silhouette` の `cluster` は元の群、
  `within` はその群までの距離 `a`、`other` と `nearest` は最も近い別の群と距離 `b`。
  `width` は `(b − a) / max(a, b)` で、両方 0 のときは 0。`mean_width` は全点の幅の平均である。
- 自分自身も含むので、1 点だけの群では `b > 0` なら幅が 1 になる。
  他の点への距離の算術平均を使う標準のシルエット幅は
  [`std::stats::partitions`](../../lib/std/stats/partitions.yu) の `silhouette_samples` で求められる。

### 同じ群の点が近くに多いか

`NeighborhoodPurity` は、索引に指定した距離を使う。`neighbor_purity k labels` は自分を除いて
`k` 番目に近い点までの距離を各点で求め、その中央値を共通の半径にする。`k` は 1 以上、点数未満。
`radius_purity radius labels` は半径を直接指定する。どちらも自分と境界上の点を含める。

`purity_result` の `cluster` は元の群、`radius` は半径、`counts` は半径内の点数、
`purity` は自群が占める重みの割合、`maximum` は重みの和が最も大きい群である。
既定では各群の点数の逆数で重み付けする。上の例で最後の点の近くには群 1 と群 5 が
1 点ずつある。群全体では 2 点と 1 点なので、重みは 0.5 と 1 になり、群 5 が勝つ。

`unweighted_purity` は各点を一票とする。`maximum` とシルエットの `other` の同点では
小さい整数ラベルを選ぶ。`neighbor_purity_with weights k labels` と
`radius_purity_with weights radius labels` では観測と同じ順で有限の非負の重みを渡す。
半径内の重みの合計が 0 なら中止する。

`s.cluster_quality p` は群ごとの幅と純度の平均 `width`、`purity`、負の幅の件数 `negative`、
`maximum` が自群と違う件数 `different` を `levels` と `sizes` とともに返す。
`s.cluster_diagnostics ids p` は各点の `id, cluster, silhouette, other, purity, maximum` を
[注釈表](annotations.md)にする。どちらも `s` と `p` の群ラベルの並びが一致する必要がある。

## 分け方を比べる

同じ観測を同じ順で並べる。`b` は `a` の群 8 を二つに割り、`c` は `a` の番号だけを変えた。

```yulang
use std::bioc::bluster::*
use std::bioc::sparse::*
use std::stats::partitions::*

my a = [8,8,8,8,3,3]
my b = [0,0,1,1,2,2]
my c = [1,1,1,1,0,0]
my links = a.link_clusters b
say links.counts.realize
say links.weights.realize
say: (a.nested_clusters b).closest
say: (a.unadjusted_pairwise_rand b).correct
say: (a.pairwise_rand c).index
say: [a,c].compare_clusterings_by rand_score
```

```text
[[2.0, 2.0, 0.0], [0.0, 0.0, 2.0]]
[[0.5, 0.5, 0.0], [0.0, 0.0, 1.0]]
[8, 8, 3]
[[2.0, 8.0], [0.0, 1.0]]
1.0
[[1.0, 1.0], [1.0, 1.0]]
```

`ClusterComparisons` では、最初の分割を基準、次の分割を比較対象にする。

| 操作 | 結果 |
| --- | --- |
| `a.link_clusters b` | 基準を行、比較対象を列とした共通の件数 `counts` と Jaccard 係数 `weights`。どちらも疎行列 |
| `a.link_clusters_by weight b` | 共通の件数と両群の件数を順に受け取る関数で重みを指定。`link_jaccard` は和集合、`link_smaller` と `link_larger` は小さい方・大きい方の件数で割る。共通部分のある組に有限の正数を返す |
| `a.nested_clusters b` | 比較対象の各群を行とし、基準の各群が占める割合を列に並べた疎行列 `proportions`。最多の群 `closest`、その割合 `fraction`、基準の各群の点から見た対応割合の平均 `ref_score` |
| `a.pairwise_rand b`、`a.unadjusted_pairwise_rand b` | 調整 Rand 指数、通常の Rand 指数を群の組に分解。対角は同じ群に残る点の組、上側は別の群のまま残る組に対応する |
| `[a,b,c].compare_clusterings` | すべての組の調整 Rand 指数。対角も自身との一致度を求める |
| `[a,b,c].compare_clusterings_by score` | 有限値を返す対称な関数を指定。対角を含む上三角で各組を一度だけ計算する |
| `g.pairwise_modularity labels` | 解像度 1 での群ごとの辺の重み `observed`、期待値 `expected`、寄与 `values`、実測と期待の比 `ratio`。対角では `cluster_graph` の重みを半分にし、`values` の対角和がモジュラリティになる |

対応表の `reference` と `alternative` はそれぞれの初出順のラベル。
群ごとの Rand 指数は `correct` の合計を `total` の合計で割ると全体の `index` になる。
調整ありでは偶然に期待される一致分を差し引く。分母が全体で 0 になる同一の分割は 1 とする。
群の組ごとの `ratio` は、下三角と分母が 0 の場所が `nil` になる。
群ごとの Rand 指数とモジュラリティは群数の二乗の領域を使う。全体の一致度だけが必要なら
`adjusted_rand_score` や `rand_score` を使う。
`cluster_graph` と `pairwise_modularity` では元の単位で重みを合計する。
合計が表現できないほど大きな値を使うときは、先に共通の倍率で重みを小さくする。

複数の設定や引き直した標本で分け方が変わるかを調べるには、
[分割の安定性](stability.md)の `cluster_sweep` と `bootstrap_stability` を使う。

## 群をまとめた疎行列を作る

`SparseClusterSummaries` の `m.sparse_sum_samples labels`、`m.sparse_mean_samples labels` は
列を、`m.sparse_sum_features labels`、`m.sparse_mean_features labels` は行をまとめる。
出力は初出順の `levels`、件数 `sizes` と圧縮列形式の `matrix`。
平均には格納していない 0 も数え、足して 0 になった要素は格納しない。
出力の各列に必要な非ゼロ要素を集めて計算するので、密な行列や入力の転置は作らない。
[注釈に従ってすべての測定行列を遅延集計する方法](annotations.md#注釈の値で測定をまとめる)もある。

## 図にする

[通行量の例](../yumark_statistics/pcatools_clusters.yu)では、`ClusterPictures` を使って
[同じ地点に対する二通りの分割](../yumark_statistics/README.md#通行量から地点を分ける)を比較する。

- `graph_plot` は 2 列の座標に辺を重ね、群をまたぐ辺を破線にする。辺の幅は相対的な重みに応じて太くする。
  `cluster_map` は主成分の番号を 0 始まりで二つ選ぶ。
  `fit.cluster_map_at [5,6,12] 0 1 graph labels` は選んだ 3 点だけに ID を添える。
- `s.silhouette_plot` は群内で幅の大きい順に並べる。`s.separation_plot p` は同じ行に純度も描く。
  ID を表示するときは `named_silhouette_plot ids`、`named_separation_plot ids p` を使う。
- `a.cluster_flow b` は二つの分割で共通の点の数を帯の太さで表す。群番号が違っても同じ点をたどれる。
- [主座標分析](../stats/ordination.md)の `fit.pcoa_plot 0 1 labels` で点を群ごとに描く。
  `fit.pcoa_plot_at [(2,"C")] 0 1 labels` は選んだ位置にだけ名前を付ける。
  `fit.pcoa_shepard ids space` では全採用軸から計算した距離と元の距離を比べ、
  ずれの大きい順に最大 4 組を表示する。二軸の図と比べる場合は採用軸数も 2 にする。
- [代表点と検査用の点](../stats/ordination.md#軸を決めるときに使わなかった点で確かめる)を
  `held.landmark_plot 0 1` で重ね、`held.landmark_plot_at [(0,"A")] 0 1` で
  検査用の先頭に名前を付ける。`held.landmark_shepard ids` は検査用の点どうしだけを比べる。
- `rows.gap_reference_plot seed 0 1` は元の列と主成分方向の各範囲で作った標本を並べる。
  [Gap 統計量](../stats/gap.md)の `gap_plot` で群数ごとの値と上下 1 誤差分を描く。
  `gap_plot_at k` は強調する群数を指定する。

## R との対応

[bluster の公開名から引く索引](bluster.md)で、分割の手法、グラフ作成、診断と分割の比較を調べられる。

[bluster の手引き](https://www.bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf)
の `approxSilhouette`、`clusterRMSD`、`neighborPurity`、`linkClustersMatrix`、`nestedClusters`、
`pairwiseRand`、`pairwiseModularity`、`compareClusterings` に対応する計算を
[合成データで照合する](../../tools/bioc/compare_clusters.py)。
`linkClusters` に対応するグラフと `TwoStepParam` の例は
[複数の分け方から共通の群を探す](ensemble.md)を参照。
ラベルの順、未定義の値、半径の境界、`mergeCommunities` の停止条件には差がある。
[検査記録](../../notes/verification/2026-12-27-bioc-clusters.md)に対象と違いをまとめた。
