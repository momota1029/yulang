# 少しずつ読みながら中心を更新する

`std::bioc::minibatch` は、全行を手元に置けない表や、後から行が届く場合に使う。
`MiniBatchClustering` の受け手は行のリスト、配列、[疎行列や遅延行列](sources.md)など。
1 行が 1 観測、各列は同じ順番で同じ尺度の測定項目を表す。群番号は中心の 0 始まりの添字である。

## すぐに分ける

`x.minibatch_kmeans seed steps size k` は k-means++ で `k` 個の初期中心を決める。
次に `size` 行の復元抽出を `steps` 回繰り返し、最後にすべての観測を最も近い中心に割り当てる。
例では 5 行から 4 行ずつ 5 回引く。初めから中心を指定したいときは
`x.minibatch_kmeans_from seed steps size initial` に中心を行として渡す。

```yulang
use std::bioc::minibatch::*

my x = [[1.0],[4.0],[6.0],[9.0],[10.0]]
my fit = x.minibatch_kmeans 17 5 4 2
say fit.centers
say (fit.state.counts,fit.sizes)
say (fit.labels,fit.inertia)
say: [[9.0],[4.0],[5.0]].predict_centers fit.centers
my initial = x.kmeans_pp 17 2
my start = initial.centers.start_minibatch
my first = x.train_minibatches initial.seed 2 4 start
my last_fit = x.train_minibatches first.seed 3 4 first.state
say (last_fit.state.centers,last_fit.seed == fit.seed)
```

```text
[[7.25], [3.25]]
([12, 8], [3, 2])
([1, 1, 0, 0, 0], 17.8125)
[0, 1, 1]
([[7.25], [3.25]], true)
```

`fit.state.counts` は学習中に各中心に割り当てた回数で、合計は 20 回になる。
`fit.sizes` は学習後の中心を使い、元の 5 行を一つずつ割り当てた件数である。
`labels` は元の行順の群番号、`withinss` は群別の距離の二乗和、`inertia` はその合計。
`x.predict_centers centers` は所属だけを返し、`x.assign_centers centers` は
これらの件数・群番号・二乗和と各行の `squared_distances` を返す。

## 途中から再開する

`initial.start_minibatch` で `minibatch_state` を作る。初期中心 `centers` の件数
`counts` はすべて 0、学習したバッチ数 `steps` も 0 から始まる。次の三つを使い分ける。

| 操作 | どの行を読むか | 戻り値 |
| --- | --- | --- |
| `block.update_minibatch state` | 渡したブロックの全行を一つのバッチとして読む | 更新後の状態 |
| `x.minibatch_pass size state` | 上から `size` 行ずつ 1 回通り、端数も含める | 更新後の状態 |
| `x.train_minibatches seed steps size state` | 毎回 `size` 行を復元抽出し、選ばれた行だけを読む | `seed` と `state` |

バッチの先頭での中心を固定して所属を決める。最小の距離が同じなら先の中心を選ぶ。
選ばれた中心は、新しい行を含めた累積件数で平均を更新する。選ばれなかった中心は動かない。
したがってバッチの区切りで結果が変わり得る。上の例では 2 回更新した時点で
`state` と `seed` を引き継ぎ、残りの 3 回を処理して同じ結果になった。
[CSV を読む例](files.md#読みながら群の中心を求める)では行を読み進めるたびに状態を渡す。

## 初期化と大きな表

`x.kmeans_pp seed k` は `indices`、`centers` と続きの `seed` を返す。
最初の 1 点は一様に選び、その後は最寄りの中心までの距離の二乗に比例して選ぶ。
未選択の点がすべて中心と重なるときは、未選択の行から一様に選ぶ。重複座標でも行番号は重ならない。
`k` は 1 以上、行数以下、乱数の種は [`std::stats::sample`](../stats/README.md) と同じ範囲を使う。

- 初期化で中心が 1 点なら 1 行だけを読む。複数の中心を選ぶときは行数分の距離情報を持ち、
  新たな中心との距離を調べるために表を繰り返し読む。
- 中心を外から指定し `train_minibatches` を使う場合、行数に比例する作業配列は不要である。
  `k` 個の中心、各中心の件数と読んでいる行だけで更新できる。
- 最後の全行の採点を省く場合は `train_minibatches`、`minibatch_pass` で止める。
  距離の比較と初期化は尺度をそろえてから二乗する。実際の二乗和を返すときは倍精度の範囲が必要になる。

[bluster](https://bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf) の
`MbkmeansParam` と同じ系列の手法である。実装では指定回数を実行し、初期化と乱数は Yulang の方式を使う。
[比較器](../../tools/bioc/compare_minibatch.py)は同じ初期中心と各バッチを与え、
[scikit-learn の partial_fit](https://scikit-learn.org/stable/modules/generated/sklearn.cluster.MiniBatchKMeans.html)
で中心の再配置を無効にした場合と照合する。
