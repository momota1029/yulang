# 分け方はどれくらい安定しているか

8 地点の位置を使い、[Ward 法](../stats/clustering.md)で 2 群、3 群、4 群に分ける。
次に 2 群に分けると決めて、8 地点から重複を許して 8 回引き直し、もう一度分割する。
元の群との一致度を、引き直した地点だけで調べよう。

[実行結果](stability.yu)

```text
[[0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 2, 2, 2], [0, 0, 0, 1, 1, 2, 2, 3]]
[0, 1]
[[24, 22], [0, 21]]
12
2
```

最初の 24 回のうち、元の群と完全に一致しなかったのは 12 回、続く 6 回では 2 回だった。
3 行目は、どの群をどの群と比較できたかを示す。元の群 0 の内部を比較できたのは 24 回、
群 1 の内部は 21 回、群 0 と群 1 の間は 22 回である。
母集団から毎回独立にデータを取り直した場合の正解率を表す値ではない。
代表点の選択をやり直す例は [PAM と CLARA](../stats/medoids.md) を参照。
同じ観測に対する複数の分割から、一つの結果と得票率を得るには[群どうしの対応](ensemble.md)を使う。

## 同じ行に複数の設定を試す

`std::bioc::stability` の `ClusterStability` は、分割を作る関数を引数に取る。
次は、各点から近い何点を結ぶかを変えて[グラフを分割する](clusters.md)例である。

```yulang
use std::bioc::stability::*
use std::bioc::graphs::*
use std::bioc::communities::*

my x = [[0.0],[1.0],[2.0],[5.0],[6.0],[8.0]]
my split k pts = (pts.make_knn_graph k).louvain.membership
my runs = x.cluster_sweep [1,2,3] split
say runs.counts
say runs.partitions
my reference = runs.partitions[0]
my s = reference.cluster_stability runs.partitions
say s.counts
```

```text
[2, 2, 2]
[[0, 0, 0, 1, 1, 1], [0, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 1]]
[[3, 3], [0, 3]]
```

どの設定でも 2 群になったが、3 点を結んだときだけ群の中身が違う。
`x.cluster_sweep settings split` は、各設定と全行を `split` に渡す。
返り値は指定の順で `settings`、群番号の列 `partitions`、各設定の群数 `counts` を持つ。
同じ設定を二度渡すと二度実行する。
`reference.cluster_stability alternatives` は、すでに求めた分割を基準の群と比較する。
各分割で行の順序をそろえる。群番号には負の値も使える。

## 引き直す位置を自分で決める

```yulang
use std::bioc::stability::*
use std::bioc::bluster::*
use std::stats::*

my rows = [[0.0],[1.0],[2.0],[3.0]]
my labels = [8,8,-4,-4]
my draws = [[2,3,1,0],[3,3,3],[1,0,0],[3,1,2,0]]
my split x = x.map: \row -> if row[0] < 2.0: 0 else: 1
my s = rows.resampled_stability draws labels split
say s.levels
say s.counts
say s.ratio
say: (rows.resampled_stability_by unadjusted_pairwise_rand mean draws labels split).counts
```

```text
[8, -4]
[[2, 2], [0, 2]]
[[just 1.0, just 1.0], [nil, just 1.0]]
[[3, 2], [0, 3]]
```

`resampled_stability` は `draws` の内側のリストに並べた 0 始まりの位置で行とラベルを一緒に取り出す。
順序を変えても、何度か同じ行を選んでもよい。上の例では 2 回目と 3 回目は 1 群しか残らない。
調整 Rand 指数の比は分母が 0 で未定義なので、これらの回を群ごとの集計から外す。
通常の Rand 指数なら、それぞれ残った群の対角に 1 回ずつ加わる。

## 乱数から選ぶ

| 呼び方 | 出力 |
| --- | --- |
| `bootstrap_indices seed n` | 復元抽出した `n` 個の添字 `values` と次の `seed` |
| `x.bootstrap_stability seed times labels fit` | `times` 回分の `summary` と次の `seed` |
| `x.bootstrap_agreement seed times labels fit` | 各回の全体の調整 Rand 指数 `values` と次の `seed` |
| `x.bootstrap_agreement_by score seed times labels fit` | 任意の一致度。`score` には選んだ元のラベルと再分割したラベルを渡す |

`fit` は観測を行とする `array (array float)` を受け取り、行の順で整数ラベルを一つずつ返す。
元のラベルを計算したときと同じ条件を使うと、抽出に伴う違いを調べられる。
`seed` の範囲は 1 から 2147483646、`times` は 1 以上。乱数は `std::stats::sample` と共通で、
`fit` から独立している。`bootstrap_indices` を行数で呼び、返った `seed` をつなげていくと
同じ抽出を一回ずつ確認できる。

### 集計方法と返り値

`cluster_stability_by`、`resampled_stability_by`、`bootstrap_stability_by` では、
通常の引数の前に比較関数と集計関数を渡す。既定は `pairwise_rand` と `median`。
通常の Rand 指数と平均を使う場合は二つ目の例のように `unadjusted_pairwise_rand mean` を指定する。

`stability_summary` の `levels` と `sizes` は元の分割におけるラベルの初出順と件数。
`ratio` はその順に[群の組ごとの一致度](clusters.md#分け方を比べる)を集計した上三角、
`counts` は各組で値を求められた回数。下三角と有効な回がない組の `ratio` は `nil` になる。
`scores` は各回の全体の一致度、`index` はその集計値である。
同一の分割で全体の指数の分母が 0 になるときは、全体の一致度を 1 とする。

独自の比較関数に渡す基準側のラベルは `levels` の位置に対応する 0 始まりの番号である。
比較関数は、出現した番号を一つずつ含む `levels`、その順で並べた正方の `ratio` と
有限な `index` を返す。集計関数は有効な値の列を受け取り、有限な数を一つ返す。

元の座標は計算の最初に一度だけ読み、配列として保持する。
疎行列や遅延行列も全体を密に読み出す。測定表の列を引き直すときは
[遅延転置](sources.md)で観測を行に置く。
群ごとの集計は元の群数を `k` として最大 `times × k(k+1)/2` 個の値を保持する。
群が多く全体の一致度だけが必要なら `bootstrap_agreement` でこの領域を省ける。

[検査記録](../../notes/verification/2026-12-27-bioc-clusters.md)には、
R が選んだ行の順を保存し、`bootstrapStability` と比べた範囲をまとめた。
