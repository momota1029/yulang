# 群を代表する観測を選ぶ

[実行例](medoids.yu) ・ [距離と分割の比較](clustering.md) ・ [統計ガイド](README.md)

9 駅の中から、三つの地域の窓口を置く駅を選びたい。各駅から最寄りの窓口までの距離を求め、
全駅での平均が小さくなるようにする。窓口は実在する駅の中から選ぶので、選んだ行の番号を使って
そのまま駅名や元のデータを取り出せる。
規模と立地など、異なる種類の列から代表点を選ぶ例は [Gower 距離](gower.md)を参照。

## 代表点を選ぶ　`std::stats::medoids`

```yulang
use std::stats::methods::*
use std::stats::medoids::*

my names = ["A","B","C","D","E","F","G","H","I"]
my x = [[0.0,1],[1.0,1],[2.0,1],
        [8.0,3],[9.0,3],[10.0,3],
        [5.0,8],[5.0,9],[5.0,10]]
my fit = x.pam 3
say: fit.medoid_values names
say fit.labels
say fit.distances
```

```text
[B, E, H]
[0, 0, 0, 1, 1, 1, 2, 2, 2]
[1.0, 0.0, 1.0, 1.0, 0.0, 1.0, 1.0, 0.0, 1.0]
```

代表点を一つずつ追加し、次に一つを別の行と入れ替えて平均距離が下がる間だけ続ける。
この方法を PAM と呼ぶ。一つの入れ替えで改善できなくても、複数の入れ替えで改善できることがある。
初期の駅を決めて試すには `x.pam_from [0,1,2]` を使う。

| 目的 | 座標の行列を渡す | 距離を渡す |
| --- | --- | --- |
| `k` 個の代表点を選ぶ | `pam k x` | `pam_distances k s` |
| 初期の行番号 `ids` から入れ替える | `pam_from ids x` | `pam_distances_from ids s` |
| 指定した行を窓口に固定する | | `assign_medoids ids s` |
| 標本ごとに代表点を選ぶ | `clara seed times width k x` | `clara_distances seed times width k s` |
| 標本の行番号を自分で決める | `clara_samples k samples x` | `clara_distance_samples k samples s` |

`std::stats::methods` の `Clustering` を取り込むと、表の最後の引数を受け手にできる。
座標の行列にはユークリッド距離を使う。`s` は [`Dissimilarity`](clustering.md) を満たす値である。
次は縦横の道のりで、当初の 2 か所と入れ替えた後の 2 か所とを比べる。

```yulang
use std::stats::methods::*
use std::stats::distance::*
use std::stats::medoids::*

my x = [[0.0,0],[1.0,0],[2.0,0],[7.0,0],[8.0,0],[9.0,0]]
my s = with_metric manhattan x
my current = s.assign_medoids [0,1]
my improved = s.pam_distances_from [0,1]
say current.objective
say improved.history
say improved.medoids
```

`medoid_fit` の `initial` は最初に選んだ順、`medoids` は最終的な群番号順の行番号である。
`medoid_values names fit` は同じ長さの列から `medoids` の順に値を取る。
`labels` は行ごとの群番号、`sizes` は群ごとの行数、`distances` は行ごとの代表点までの距離、
`objective` はその平均である。`history` は初期配置での平均と入れ替えごとの平均を並べた列で、
`swaps` は採用した入れ替えの回数を表す。

- 観測数を `n` として `1 ≤ k ≤ n` とする。行番号は 0 始まりで重複を許さない。
  距離は有限かつ非負で、行番号の小さい方を先に渡す。対角は 0 とする。
- 初期配置を作るときに同点なら後の行を選ぶ。代表点は自分自身の群に入り、
  残りの行で最寄りが複数なら小さい行番号の代表点を選ぶ。群番号は観測の初出順で 0 から振る。
- PAM は `k < n` のときに `n(n−1)/2` 個の距離を配列に保持する。
  各行の最寄りと次に近い距離を記録し、候補を一つ加えた費用に、外す代表点ごとの差を加える。
  全候補の評価は入れ替え 1 回につき `O(n²)` である。

## 全体を標本で近似する

CLARA は小さな標本で PAM を実行し、その代表点までの距離を**全行**で評価する。
次は 6 行から 4 行ずつ 6 回選び、平均距離が最小の試行を残す例である。

```yulang
use std::stats::medoids::*

my x = [[0.0],[1.0],[2.0],[7.0],[8.0],[9.0]]
my a = clara 17 6 4 2 x
say a.selected
say a.sample
say a.fit.medoids
say: a.local_fit.medoid_values a.sample
my b = clara_samples 2 [[0,2,3,5],[1,2,4,5],[0,1,3,4]] x
say b.scores
```

`selected` は採用した試行の番号で、同点なら最初の試行を残す。`scores` は試行順の平均距離である。
`sample` は元の表の行番号、`local_fit` は標本内の PAM の結果、`fit` はその代表点を固定した
全行への割り当てである。`local_fit.medoids` は標本内の位置なので、元の表の行を取るには
`fit.medoids` を使う。群の初出順は標本と全体で異なることがある。

`times` は 1 以上、`k ≤ width ≤ n` とする。種 `seed` は 1 から 2147483646 までの整数で、
戻り値にも次の `seed` がある。最初は非復元抽出し、以降はそれまでの最良の代表点を含めて引く。
`width = n` なら抽出を省き、`width = k` なら最初の抽出で位置が確定する。
`samples` を直接渡すと、各標本に書いた順を保って使う。標本内の位置は重複させない。

全行間の距離を保存せずに済む。標本の大きさを `q` とすると、保持する距離は標本内の
最大 `q(q−1)/2` 個と全体の割り当てに使う行ごとの値である。
[実行例](medoids.yu)では、さらに駅を引き直して[分け方の安定性](../bioc/stability.md)も調べる。

[R の PAM](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/pam.html)、
[CLARA](https://stat.ethz.ch/R-manual/R-devel/library/cluster/html/clara.html)、
[入れ替え費用の計算](https://arxiv.org/abs/1810.05691)を参照。
[検査記録](../../notes/verification/2026-12-27-bioc-clusters.md)に照合範囲と実装上の違いをまとめた。
