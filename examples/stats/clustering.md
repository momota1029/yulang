# 距離から群を作り、分割を比較する

[実行例](clustering.yu) ・ [統計ガイド](README.md)

```yulang
use std::stats::methods::*

my rows = [[0,1],[1,2],[8,7],[2,3],[5,8],[0,7]]
my tree = rows.hclust_ward
my labels = tree.cut 3
say labels
say: rows.silhouette_samples labels
say: rows.silhouette_score labels
my fit = rows.kmeans 30 [[0,1],[8,7],[0,7]]
say: labels.adjusted_rand_score fit.labels
```

上の例では 3 群のラベルが `[0,0,1,0,1,2]` になり、6 点目だけが単独の群に入る。
各点のシルエット係数はその点の群内と他群への平均距離を比較する。単独の群では 0 とする。
最後は同じ行に対する k-means と階層クラスタの分割を、群番号の付け方によらず比較する。
各群を代表する行を一つずつ選ぶ例は [PAM と CLARA](medoids.md) を参照。
数値とカテゴリが混じった表には、[Gower 距離](gower.md)を使える。
距離の表から点の配置を求めるには[主座標分析](ordination.md)を使う。
群数の候補ごとにばらつきを比較するには [Gap 統計量](gap.md)を使う。

## 距離を選ぶ　`std::stats::distance`

| 計算 | 関数 |
| --- | --- |
| 2 列の距離 | `euclidean x y`、`manhattan x y`、`chebyshev x y`、`canberra x y` |
| 向き、相関、異なる成分の割合 | `cosine_distance x y`、`correlation_distance x y`、`hamming_distance x y` |
| 二つの真偽列の集合差 | `jaccard_distance x y`。両方が空集合なら 0 |
| 行列 x の各行から行列 y の各行まで | `distances_to f x y`。SciPy の cdist に対応する |
| 全行間のユークリッド距離 | `pairwise_distances rows` |
| 行に対する距離関数を固定 | `with_metric f rows`。自作関数も使える |
| 行番号から距離を求める | `indexed_distances n f`。点数と関数だけを渡す |
| 距離行列を再利用 | `precomputed matrix`。対称で対角が 0 の正方行列を受け取る |

コサイン距離はノルムが正の列、相関距離は分散が正の列を使う。Canberra 距離で
両方の成分が 0 ならその項は 0。数値行列には有限の値を使い、列数を揃える。
`with_metric`、`indexed_distances` と `precomputed` は `distance_space` を返す。

```yulang
use std::stats::methods::*
use std::stats::distance::*

my rows = [[0,1],[1,2],[8,7],[2,3],[5,8],[0,7]]
my d = rows.with_metric manhattan
say: d.distance 0 1
say d.condensed_distances
say: (d.linkage_average).cut 3
say: rows.distances_to euclidean [[1,1],[5,4]]
```

`Distances` のメソッドは `std::stats::methods` から開く。`distance space i j` は
対角を 0 とし、順序を小さい添字からに揃える。`distance_matrix space` は正方行列、
`condensed_distances space` は上三角を行順に並べた列。4 点なら (0,1)、(0,2)、
(0,3)、(1,2)、(1,3)、(2,3) の順で、SciPy の pdist と R の dist に対応する。

### 自作の距離を渡す

行番号から距離を計算できるなら、`indexed_distances n f` または `n.indexed_distances f` を使える。
点数 n は 1 以上。作るときには f を呼ばず、行番号を並べた配列も作らない。
`distance` で問い合わせるときに 0 ≤ i < j < n の順で呼び、距離が有限で非負かを調べる。
対角は f を呼ばずに 0 を返す。各組では同じ距離を返す関数を使う。

```yulang
use std::stats::distance::*
use std::stats::methods::*
use std::stats::ordination::*

my $reads = 0
my between i j =
    &reads += 1
    1.0*(j-i)
my n = 1000000000
my source = n.indexed_distances between
my model = source.landmark_pcoa [100,500000000,0] 1
say $reads
my xy = model.project_landmarks [1,999999999,100] source
say $reads
say: euclidean xy[0] xy[1]
```

10 億点が 1 ずつ離れている直線に[代表点を三つ置く](ordination.md#代表点で軸を決め必要な行だけを投影する)。
3 組で軸を決め、代表点以外の 2 点を加えると読み取りは累計 9 回になる。
`distance_matrix` を指定すればこの場合も全点の正方行列を作るので、必要な範囲を選んで使う。

`Dissimilarity` を実装した型は `point_count` と `distance_of pair` を提供する。
`pair` は添字を 2 個並べた `list int` で、ライブラリからは 0 ≤ i < j < point_count
のときに `[i,j]` を渡す。対称で有限かつ非負の距離を仮定する。

```yulang
use std::stats::distance::*
use std::stats::methods::*

struct stations {km:list float} with:
    impl Dissimilarity:
        pub s.point_count = builtin::length s.km
        pub s.distance_of pair = s.km[pair[1]]-s.km[pair[0]]

my stops = stations {km:[0,1,6,8]}
my tree = stops.linkage_complete
say: tree.cut 2
say: stops.silhouettes (tree.cut 2)
say: stops.density_clusters 2 2
```

ここでは駅を起点からの距離順に並べている。距離の表をファイルから読みたい場合は、
`precomputed` に渡して同じメソッドを使える。

## 階層クラスタと密度クラスタ　`std::stats::cluster`

行間のユークリッド距離を使うときは `rows.hclust_ward` のように行列を、
距離の計算方法を指定するときは `space.linkage_average` のように
`Dissimilarity` の実装を渡す。2 点以上から `cluster_tree` を作る。
`Clustering` は同名のメソッドを提供する。既存の `hclust` と `linkage` も利用できる。

| 行列から | 距離から | 群間の距離 |
| --- | --- | --- |
| `hclust_single` | `linkage_single` | 要素間の最小値 |
| `hclust_complete` | `linkage_complete` | 最大値 |
| `hclust_average` | `linkage_average` | すべてのペアの平均。併合時は各群の大きさで重みを付ける |
| `hclust_weighted` | `linkage_weighted` | 併合前の 2 群を同じ重みで平均する |
| `hclust_ward` | `linkage_ward` | 群内平方和の増加量の 2 倍の平方根。R の ward.D2 に対応 |

Ward 法にはユークリッド距離を使う。自作の距離や距離表がこの条件を満たすかは検査しない。
同じ距離では直前の候補を優先し、候補のないときは保持中の位置の順に選ぶ。
同順位での併合順は他の処理系と異なることがある。階層の構築は距離表をメモリに保持し、
点数の二乗に比例する領域を使う。

- `linkage_matrix t`、`t.linkage_matrix` の各行は左右の子の番号、高さ、併合後の大きさ。
  葉は元の行番号、i 番目の併合は `t.size+i` で、ともに 0 始まり。
  各列は `t.left`、`t.right`、`t.heights`、`t.merged_sizes` でも読める。
- `cut_tree k t`、`t.cut k` は k 群まで併合する。ラベルは元の行の初出順に 0 から付ける。
- `cut_height h t`、`t.cut_height h` は高さ h 以下のすべての併合を含める。
- `cophenetic_distances t`、`t.cophenetic_distances` は、2 点が初めて同じ群になる高さを
  `condensed_distances` と同じ順に返す。

### 全体を二つずつに分ける

`diana rows` はすべての観測が入る群から始める。群の中の 2 点の最大距離を直径とする。
直径が最大の群から、ほかの点までの平均距離が最大の点を取り出して新しい群を作る。
新しい群の方が近い点があれば、二つの平均距離の差が大きい順に 1 点ずつ移し、そのたびに平均を更新する。
各点の計算で自分までの距離は除く。同点なら元の行番号が小さい点を優先する。

```yulang
use std::stats::cluster::*
use std::stats::methods::*

my x = [[0.0],[1.0],[2.0],[7.0],[8.0],[9.0]]
my t = x.diana
say t.heights
say t.leaf_order
say t.leaf_heights
say t.leaf_depths
say: t.cut 2
say: x.diana_groups 2
say: t.cut_height 1.0
```

```text
[1.0, 1.0, 2.0, 2.0, 9.0]
[0, 1, 2, 3, 4, 5]
[2.0, 1.0, 1.0, 2.0, 1.0, 1.0]
[2, 3, 3, 2, 3, 3]
[0, 0, 0, 1, 1, 1]
[0, 0, 0, 1, 1, 1]
[0, 1, 1, 2, 3, 3]
```

座標にはユークリッド距離を使う。`Dissimilarity` の値には `diana_distances space` を使う。
どちらも `cluster_tree` を返す。2 点以上が必要で、距離を上三角の配列に一度だけ記録する。
`k` 群への分割だけが必要なら `diana_groups k rows`、`diana_distance_groups k space` が使える。
`k` は 1 から観測数の範囲で、両端では距離を計算しない。

同じ直径の分割が連続するときは、葉の間の境界を同じ高さなら右から順に併合する。
途中で止める場合も、指定した群数に達した高さと同じ直径の群まで調べる。
そのため `x.diana_groups k` と `x.diana.cut k` で境界の選び方がそろう。

### 木の読み方

`leaf_order t` は左からの葉の並びを元の行番号で返す。`leaf_heights t` は各葉が最初に合流する高さ、
`leaf_depths t` は根に至る辺の数をともに**元の行順**で返す。`hierarchy_coefficient t` は
各葉について `1 − 合流の高さ / 根の高さ` を平均し、`just` に包んで返す。根の高さが 0 なら `nil` になる。
この 4 関数は木のメソッドとしても使える。係数は [DIANA](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/diana.html)
の木では分割係数、[AGNES](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/agnes.object.html)
の木では凝集係数に対応する。[照合範囲と同じ高さの例](../../notes/verification/2026-12-27-bioc-clusters.md)も参照。

木と群を描くには `t.cut_dendrogram k ids` を使う。行の木と列の木を
[ヒートマップ](../bioc/heatmaps.md)に添え、同じ順で別の測定表を並べることもできる。

### 密度で群を作る

`dbscan radius min_samples rows` と `density_clusters radius min_samples space` は
正の半径以内に自分を含めて min_samples 点以上あれば中心点とする。戻り値の `core` は
中心点を示す真偽列、`labels` は境界点も含む所属先、`clusters` は群の数、`noise` は
所属先のない点の数。境界点が複数の群に接するときは先に到達した群に割り当てる。
所属先のない点のラベルは -1。近傍のリストは保持せず、全点間の距離を調べる。

## 分割の評価　`std::stats::partitions`

ラベルは負の値や飛び番を含む整数列。-1 も一つの群として計算する。DBSCAN の
ノイズを除く場合は観測とラベルの両方から同じ行を除く。

- `silhouette_samples rows labels` は行別の値、`silhouette_score rows labels` はその平均。
  `silhouettes space labels` では自作の距離も使える。
- `calinski_harabasz rows labels` は群間と群内の分散の比、
  `davies_bouldin rows labels` は各群の広がりと重心間の距離を比較する。
  これらとシルエット係数は 2 群以上、行数未満の分割に使う。
  群内平方和が 0 のときは前者を 1、重心間距離が 0 の対の寄与は後者で 0 とする。
- `partition_scores reference labels` は Rand 指数、調整 Rand 指数、Fowlkes–Mallows 指数、
  自然対数での相互情報量、均質性、完全性、V-measure をまとめて返す。
  `PartitionComparison` のメソッドまたは `rand_score`、`adjusted_rand_score`、
  `fowlkes_mallows`、`mutual_info_score`、`normalized_mutual_info` で個別の値も取得できる。
  正規化相互情報量の分母には二つのエントロピーの算術平均を使う。
