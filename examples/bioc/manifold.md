# 地図にしたとき、どの点の近所が変わったか

元の表と地図で、同じ観測を同じ行番号に置く。
`std::bioc::manifold` の `EmbeddingDiagnostics` は行どうしの距離の順位を調べる。
地図を回したり、全体を一定の倍率で拡大したりしても順位は同じになる。

## 近づいた点と離れた点を見分ける

例では、一直線の上にある 7 地点のうち 2、4、5 番の位置を地図で入れ替えた。
0 番の元の近所は 1、2 番で、地図での近所は 1、4 番になった。
4 番は元の 4 位から入ってきたため、`intrusions` に `4 - 2 = 2` を加える。
2 番は地図で 5 位に退いたため、`omissions` に `5 - 2 = 3` を加える。

```yulang
use std::bioc::manifold::*

my original = [[0.0],[1.0],[2.0],[4.0],[9.0],[10.0],[11.0]]
my map = [[0.0],[1.0],[10.0],[4.0],[2.0],[9.0],[11.0]]
my score = original.embedding_quality 2 map
say score.shared
say score.intrusions
say score.omissions
say (original.embedding_quality_at 2 [4,3,4] map).shared
say: original.trustworthiness 2 original
say: original.continuity 2 map == map.trustworthiness 2 original
```

```text
[1, 1, 0, 1, 0, 1, 1]
[2, 2, 7, 2, 7, 2, 2]
[3, 3, 7, 3, 6, 2, 2]
[0, 1, 0]
1.0
true
```

`embedding_quality k map original` は上と同じ計算を関数で書いた形。
`embedding_report` の `ids` は調べた行番号、`subjects` は元の行数 n。
自分の行は除き、同距離なら小さい行番号を先にする。近傍の大きさは 0 < k < n/2 とする。

| 結果 | 読み方 |
| --- | --- |
| `shared` | 両方の上位 k 点に入った点数。行ごとに返す |
| `retention` | `shared / k` の行平均 |
| `lcmc` | `retention` から無作為な近傍での期待値 k/(n−1) を引いた値 |
| `local_trustworthiness` | 1 から `intrusions` を最悪の損失 k(2n−3k−1)/2 で割った値を引く |
| `local_continuity` | 同じ式で `omissions` を使う |
| `trustworthiness`、`continuity` | 上の 2 指標の行平均。どちらも 1 に近いと近傍をよく保っている |

## 入れ替わった相手の順位と距離を取り出す

`neighborhood_changes k id map original` で、調べたい 1 行を指定する。
`neighborhood_delta` の `kept` は近所に残った点、`lost` は離れた点、
`gained` は新しく入った点。それぞれに行番号と前後の順位、距離を持つ
`neighbor_shift` が並ぶ。行番号は 0 始まり、順位は 1 始まり。

```yulang
use std::bioc::manifold::*
use std::stats::distance::*
my original = [[0.0],[1.0],[2.0],[4.0],[9.0],[10.0],[11.0]]
my map = [[0.0],[1.0],[10.0],[4.0],[2.0],[9.0],[11.0]]
my delta = original.neighborhood_changes 2 0 map
say: delta.kept.map: \p -> p.id
say: delta.lost.map: \p -> (p.id,p.original_rank,p.display_rank)
say: delta.gained.map: \p -> (p.id,p.original_rank,p.display_rank)
say [delta.lost[0].original_distance,delta.lost[0].display_distance]
my d = with_metric manhattan original
my e = with_metric euclidean map
say: (d.neighborhood_changes_distances 6 2 e).kept.map: \p -> p.id
```

```text
[1]
[(2, 2, 5)]
[(4, 4, 2)]
[2.0, 10.0]
[1, 0, 3, 4, 5, 6]
```

`kept` と `lost` は元の順位順、`gained` は地図での順位順になる。
`lost` の `display_rank - k` を合計すれば `omissions`、
`gained` の `original_rank - k` を合計すれば `intrusions` が分かる。
`neighborhood_changes_distances` には距離の読み手を渡せる。
入れ替わりだけを見る場合は k を n−1 まで広げられる。
このとき地図に全点が残り、全員の順位と距離を一覧にできる。

## 距離を替え、複数の k を一度に見る

生の座標を渡す `embedding_sweep`、`embedding_sweep_at` の距離はユークリッド距離。
`embedding_quality_distances`、`embedding_sweep_distances` には
[距離の読み手](../stats/clustering.md#自作の距離を渡す)を二つ渡す。
`embedding_quality_distances_at`、`embedding_sweep_distances_at` は調べる行も指定する。
`_at` の付く関数では、順位の母集団を全行に保ったまま、指定行だけを順に集計する。
行や k を重ねて指定でき、同じ行を 2 回入れれば平均にも 2 回寄与する。

```yulang
use std::bioc::manifold::*
use std::stats::distance::*

my a = with_metric manhattan [[0,0],[1,0],[2,0],[4,0],[9,0],[10,0],[11,0]]
my b = with_metric euclidean [[0],[1],[10],[4],[2],[9],[11]]
my results = a.embedding_sweep_distances_at [2,1,2] [0,1,5] b
say: results.map: \r -> r.shared
say results[0].subjects
```

```text
[[1, 1, 1], [1, 1, 0], [1, 1, 1]]
7
```

q 行について s 通りの k を指定しても、距離を読む回数は各表で q(n−1) 回。
1 行の順位を一度求め、近傍を広げながら損失を更新する。
作業用の順位と出力に必要な領域は合わせて O(n + qs)。
`find_knn_distances k space` は同じ距離の読み手から近い順に k 点を選び、
`find_knn` と同じ `neighbor_result` を返す。距離表を [Isomap](isomap.md) に渡すときにも使える。

## 近傍表が手元にあるとき

[近傍検索](neighbors.md)の結果が二つあれば `neighbor_overlap` を使える。
同じ順序の問い合わせ行、同じ番号の参照点を使う。近傍の大きさは異なってもよい。

```yulang
use std::bioc::neighbors::*
use std::bioc::manifold::*
my x = [[0.0],[1.0],[2.0],[4.0],[9.0]]
my narrow = x.find_knn 1
my wide = x.find_knn 2
my kept = narrow.neighbor_overlap wide
say kept.shared
say [kept.mean_recall,kept.mean_precision,kept.mean_jaccard]
```

```text
[1, 1, 1, 1, 1]
[1.0, 0.5, 0.5]
```

共通数を元の集合の大きさで割ると `recall`、地図の集合の大きさで割ると `precision`、
和集合の大きさで割ると `jaccard` になる。分母が 0 のときはそれぞれ 1 とする。
行平均には `mean_` を付ける。参照点数と近傍表の要素数に比例する時間で計算する。
近傍の外の順位は不要。

式は [scikit-learn の trustworthiness](https://scikit-learn.org/stable/modules/generated/sklearn.manifold.trustworthiness.html)
と [coRanking の LCMC](https://rdrr.io/cran/coRanking/man/LCMC.html) を参照。
