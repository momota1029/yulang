# 近い地点を探す

`std::bioc::neighbors` では **1 行を 1 点、列を座標** とする。
[PCAtools](pcatools.md) の得点 `fit.rotated` と同じ向きである。
`find_knn` は同じ表の自分の行を除いて探す。
`query_knn` は別の表の各点から元の表の全行を探す。

```yulang
use std::bioc::neighbors::*

my sites = [[0.0],[1.0],[-1.0],[1.0],[4.0]]
my idx = sites.build_index
my near = idx.find_knn 2
say near.index
say near.distance
my other = idx.query_knn 1 [[1.0],[3.5]]
say other.index
say other.neighbor_hits.subject_counts
```

```text
[[1, 2], [3, 0], [0, 1], [1, 0], [1, 3]]
[[1.0, 1.0], [0.0, 1.0], [1.0, 2.0], [0.0, 1.0], [3.0, 3.0]]
[[1], [4]]
[0, 1, 0, 0, 1]
```

添字は 0 始まり。同じ座標を持つ別の点は候補に残る。
距離が等しい場合は元の表での行番号の小さい順に返す。
`neighbor_result` の `index` と `distance` は同じ位置で対応し、
`nsubjects` は元の表の行数を保持する。`neighbor_hits` はこの対応を
`std::bioc::vectors` の `hits` に変換する。`query_counts` は探した点ごとの件数、
`subject_counts` は元の表の点ごとに選ばれた回数を返す。

## 距離と探索範囲

[BiocNeighbors](https://bioconductor.org/packages/release/bioc/html/BiocNeighbors.html)
のうち、全候補を調べる探索を扱う。
`Neighbors` のメソッド `x.find_knn 2` と関数 `find_knn 2 x` は同じ計算をする。
次の `x` は行列または `neighbor_index`、`q` は問い合わせ用行列である。

| R の入口 | Yulang での呼び出し | 結果 |
| --- | --- | --- |
| `buildIndex` | `sites.build_index` | 複数回使えるユークリッド距離の索引 |
| `findKNN` | `x.find_knn k`、`x.find_knn_at k ids` | 全行または `ids` の各行に近い順に最大 k 件 |
| `queryKNN` | `x.query_knn k q` | q の各行に近い順に最大 k 件 |
| `findDistance` | `x.find_distance k` | 各行から k 番目に近い行までの距離 |
| `queryDistance` | `x.query_distance k q` | q の各行から k 番目の行までの距離 |
| `findNeighbors` | `x.find_neighbors r`、`x.count_neighbors r` | 距離 r 以下の点、またはその件数 |
| `queryNeighbors` | `x.query_neighbors r q`、`x.count_query_neighbors r q` | q の各行から距離 r 以下の点、またはその件数 |
| `findMutualNN` | `x.find_mutual_nn k1 k2 q` | 互いの近傍に入る行番号の組 `first` と `second` |

`find_knn_at` は `ids` の順序と重複を保ち、全行から候補を選ぶ。
0 件の指定では各行とも空になり、候補数を上回る k なら全候補を返す。
距離だけを求める場合の k は 1 から候補数まで。
相互近傍では x の各行から q の上位 k2 件、q の各行から x の上位 k1 件を調べ、
両方に現れる組を返す。`first` は x の添字、`second` は q の添字である。

点ごとに異なる半径を使う場合は `find_neighbors_each`、`count_neighbors_each`、
`query_neighbors_each`、`count_query_neighbors_each` に、問い合わせ行と同じ長さの列を渡す。
半径と距離関数の戻り値は有限の非負値で、半径 0 でも座標が同じ点を拾える。

```yulang
use std::bioc::neighbors::*
use std::stats::distance::*

my a = [[0.0,0.0],[3.0,4.0],[3.0,0.0]]
my city = a.build_index_by manhattan
say: city.find_distance 1
say: (city.find_neighbors_each [3.0,4.0,2.0]).index
say: city.count_query_neighbors 2.0 [[3.0,2.0]]
```

```text
[3.0, 4.0, 3.0]
[[2], [2], []]
[2]
```

`build_index_by` に渡す関数は、問い合わせ行と候補行を順に受け取る。
`cosine_index` は両側の各点を単位長に直してユークリッド距離を測り、ゼロベクトルは原点に置く。
一般統計の `cosine_distance` は 1 から余弦を引く定義で、零ベクトルを受け付けない。

## 低次元の座標を何度も検索する

基準の点が多く、列が少ないときは `kd_index` で k-d 木を作っておくと、
離れた領域の距離計算をまとめて省ける。`cosine_kd_index` では `cosine_index` と
同じ正規化を行ってから木を作る。どちらも元の行番号を返し、同じ索引で
上位 k 件、半径内の点、件数、相互近傍、近傍グラフを求められる。

```yulang
use std::bioc::neighbors::*

my sites = [[-4.0],[-3.0],[-2.0],[-1.0],[0.0],[1.0],[2.0],[3.0],[4.0]]
my idx = sites.kd_index
my q = [[0.5],[-3.75]]
say: (idx.query_knn 2 q).index
say: idx.count_query_neighbors 0.5 q
```

```text
[[4, 5], [0, 1]]
[2, 1]
```

最初の問い合わせでは、座標 0 と 1 の両方が半径 0.5 の境界にある。
分割面までの距離が検索の上限を超えたときだけ、反対側の点をすべて省く。
上限と等しいときには両側を調べるので、離れた枝でも同距離の小さい行番号が優先される。
列数が多い場合や同じ座標が多い場合は、ほぼ全点を調べることがある。
任意の距離関数を指定する場合は `build_index_by` で全点を調べる。

## 新しい測定を射影する

[実行例](neighbors.yu)では 4 地点を使って PCA を当てはめ、測定項目の順が異なる
新しい 2 地点を同じ軸に射影する。得点から最も近い地点名、各地点が選ばれた回数、
それぞれ半径 0.2 と 0.3 以内にある地点数を求める。

[実行結果](neighbors.yu)

```text
[North, East]
[1, 0, 0, 1]
[1, 0]
```

## 近傍をグラフにする

`std::bioc::graphs` は [bluster](https://bioconductor.org/packages/release/bioc/html/bluster.html)
の近傍グラフを[圧縮列の隣接行列](sparse.md)で表す。行が出発点、列が到着点である。
全地点の近傍を一度求めておくと、同じ順位表から重みだけを変えてグラフを作れる。

```yulang
use std::bioc::neighbors::*
use std::bioc::graphs::*
use std::bioc::sparse::*

my x = [[0.0],[1.0],[2.0],[7.0]]
my ids = (x.find_knn 1).index
say ids
say ids.directed_knn_graph.col_nonzeros
say ids.knn_graph.row_sums
say: (ids.snn_graph_by snn_number).row_sums
my strong pair = if pair.count > 1: snn_jaccard pair else: 0.0
say: (ids.snn_graph_by strong).row_sums
```

```text
[[1], [0], [1], [2]]
[1, 2, 1, 0]
[1.0, 2.0, 2.0, 1.0]
[3.0, 3.0, 3.0, 1.0]
[1.0, 1.0, 0.0, 0.0]
```

`NeighborGraphs` のメソッドに加え、`snn_graph_by snn_number ids` のように関数でも呼べる。

| R の入口 | 座標または索引から | 全地点の近傍の添字から |
| --- | --- | --- |
| `makeKNNGraph`、`neighborsToKNNGraph` の有向グラフ | `x.make_directed_knn_graph k` | `ids.directed_knn_graph` |
| 同じ関数の無向グラフ | `x.make_knn_graph k` | `ids.knn_graph` |
| `makeSNNGraph`、`neighborsToSNNGraph` の順位による重み | `x.make_snn_graph k` | `ids.snn_graph` |
| 同じ関数で重みを指定する場合 | `x.make_snn_graph_by weight k` | `ids.snn_graph_by weight` |

各行には自分自身を含めず、異なる点の添字を近い順に入れる。
無向の近傍グラフは一方からでも選ばれれば両向きに 1 を入れる。互いに選んでも重みは 1。
有向・無向ともに半径内の点など行ごとに件数が異なる入力も受け取る。

共有近傍グラフでは全行で同じ件数 k が必要である。自分を順位 0、次を順位 1 として、
共通点を持つ異なる 2 点の組ごとに `shared_neighbors` を重み関数に渡す。
その `count` は共通点数、`rank_sum` は共通点の両側の順位の和の最小値である。
重みの戻り値は有限で非負とし、0 の場合は辺を置かない。

- `snn_rank` は k から `rank_sum` の半分を引き、結果が 0 なら 0.000001 を使う。
- `snn_number` は `count` をそのまま使う。
- `snn_jaccard` は `count` を和集合の大きさ `2 * (k + 1) - count` で割る。

各点が誰の近傍かを先に調べ、共通点を持つ組だけをたどる。
人気の点が多くの行に現れると、出力の辺の数自体が点数の二乗に近づく場合がある。
[比較器](../../tools/bioc/compare_graphs.py)は bluster のグラフを隣接行列に変換して照合する。
作った無向グラフ `g` から群を見つけるときは `std::bioc::communities` の `g.louvain` を使う。
[群の分割と比較](clusters.md)には、もとの索引を近傍純度の計算に再利用する例もある。

## 計算量と照合範囲

基準の表は空でない有限な行列を使う。配列、リスト、圧縮列、遅延行列を受け取り、
索引作成時に基準の全行を密な配列にする。問い合わせ側は行ごとに読む。
相互近傍では両側の索引を作る。高次元の疎な入力では必要なメモリに注意する。

基準の点数が n なら、各点の探索で最大 n 回の距離計算を行う。上位 k 件には
最大 k 件のヒープを使い、距離表全体を保存しない。件数だけを数える場合は各点の
近傍リストを作らない。k-d 木は軸を順番に選び、区間ごとの安定整列で中央の点を決める。
構築に O(n log² n) 時間と点の表に加えて O(n) の作業領域を使う。探索中に保留する
区間は O(log n) 個。半径内の点は行番号、距離の順で安定整列して同距離の順をそろえる。
近似探索と R の索引の読み書きは扱わない。
[数値照合](../../tools/bioc/compare_neighbors.py)は BiocNeighbors の
`ExhaustiveParam` と比較する。同距離の例では別途、添字を含む全件の整列と照合し、
分割面上で同じ座標を繰り返す場合には全探索と木を使う探索を照合する。
