# 複数の分け方から共通の群を探す

[分割の安定性](stability.md)と同じ 8 地点を使う。まず [PAM](../stats/medoids.md) で 2 群、
[Ward 法](../stats/clustering.md)で 3 群と 4 群に分ける。各地点について、三つの結果のうち
いくつが同じ分け方を支持したかを調べる。

[実行結果](ensemble.yu)

```text
[[0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 1, 2, 2, 2], [0, 0, 0, 1, 1, 2, 2, 3]]
[0, 2, 5, 9]
[just 0, just 0, just 0, just 2, just 2, just 1, just 1, just 1]
[3, 3, 3, 2, 2, 3, 3, 3]
[3, 2, 2, 1]
[0, 1, 1, 1]
[0, 0, 0, 1, 1, 1, 1, 1]
```

4、5 地点目は 2 群に分けたときには離れている。3 群、4 群に分けたときにはどちらも同じ
2 地点だけの群を作る。3 行目で両地点は群 2 に入り、4 行目でそれぞれ 3 票のうち 2 票を得ている。

## 群と群を結ぶ

`std::bioc::ensemble` の `ClusterEnsemble` は、分割の列に対するメソッドを提供する。
各分割は同じ順序の観測に対する整数の列である。分割内の群はラベルの初出順に並べる。
`link_clusterings` は一つの群を一つの頂点とし、別の分割の群との間に共通の観測があれば辺を張る。
分割が違えば、同じ番号でも別の頂点にする。

```yulang
use std::bioc::ensemble::*
use std::bioc::bluster::*
use std::bioc::sparse::*

my a = [0,0,1,1]
my b = [7,8,8,8]
my g = [a,b].link_clusterings_by link_smaller
say g.partition
say g.levels
say g.vertices
say g.counts.realize
```

```text
[0, 0, 1, 1]
[0, 1, 7, 8]
[[0, 0, 1, 1], [2, 3, 3, 3]]
[[0.0, 0.0, 1.0, 1.0], [0.0, 0.0, 0.0, 2.0], [1.0, 0.0, 0.0, 0.0], [1.0, 2.0, 0.0, 0.0]]
```

戻り値 `cluster_links` の `partition`、`levels`、`sizes` は頂点ごとの分割番号、元のラベル、観測数。
`offsets` は各分割の頂点の開始位置と末尾の次の位置である。
`vertices[j][i]` は分割 `j` で観測 `i` が属する頂点を指す。添字はすべて 0 から数える。

`counts` は共通の観測数、`weights` は重みを格納する対称な[疎行列](sparse.md)である。
`link_clusterings` は Jaccard 係数を使う。`link_clusterings_by` には
[2 通りの比較](clusters.md#分け方を比べる)と同じく `link_jaccard`、`link_smaller`、
`link_larger` や独自の関数を指定できる。重みの関数は共通部分の個数、先の群の大きさ、
後の群の大きさを受け取り、有限な正の値を返す。共通部分のある組ごとに 1 度だけ呼ぶ。

## 各観測に結果を戻す

`cluster_consensus` は `weights` のグラフを [Louvain 法](clusters.md)で分割する。
`cluster_consensus_at` には解像度を渡せる。返り値の `groups.membership` は頂点に付いた新しいラベルである。
観測ごとに各分割の頂点をたどり、新しいラベルに 1 票ずつ入れる。
グラフの分割を自分で与える場合は `cluster_votes` に頂点順のラベルを渡す。

```yulang
use std::bioc::ensemble::*

my g = link_clusterings [[0,0,1,1],[7,8,8,8]]
my v = g.cluster_votes [-1,10,-1,10]
say v.labels
say v.counts
say v.support
```

```text
[just -1, nil, just 10, just 10]
[2, 1, 2, 2]
[1.0, 0.5, 1.0, 1.0]
```

`labels` は単独で最多票を得たラベルを `just` で返し、同票なら `nil` にする。
`counts` は最多票数、`support` はそれを分割の数で割った値である。全体の半数を下回る場合もある。
同じ分割を 2 回渡せば 2 票になるので、重複した設定を含めるかは入力を作るときに決める。

## 群の重心をもう一度分ける

元の群の中で観測を分けたくないときには `x.two_step_clusters first second` を使う。
`first` は各観測に対する整数ラベルを、`second` は重心ごとの整数ラベルを返す関数である。
先頭の例では、出力の最後の 3 行が、初めの 4 群の大きさ、各重心に付いたラベル、
元の 8 地点に戻したラベルを示す。重心は群の大きさにかかわらず 1 点として扱う。

1 段目が済んでいれば `x.recluster_centers labels second` から始められる。
どちらも `levels`、`sizes`、`centers`、`second`、`labels` を返す。`two_step_clusters` は
最初のラベル `first` も返す。2 段目のラベルは元の整数を保ち、番号を振り直さない。
どちらも遅延行列から各値を一度だけ読む。`two_step_clusters` は座標全体を配列に取り込み、
`recluster_centers` は群ごとに必要な列を読む。

[R と照合した範囲](../../notes/verification/2026-12-27-bioc-clusters.md)も参照。
