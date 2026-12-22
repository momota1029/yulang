# 群内の計算と予測用の変換

## 元の行に戻す　`std::stats::group`

```yulang
use std::stats::*
use std::stats::methods::*
use std::stats::series::*

my keys = ["B","A","B","A","B","A"]
my values = [9,4,6,4,3,5]
my g = values.group_by keys
say (g.levels, g.sizes, g.mean.values)
say g.rank
say: g.broadcast median
say: g.transform cumsum
```

`group_indices keys` は初出順の `levels` と、各群に属する元の行番号 `indices` を返す。
`group_by keys values` は値の列も保持する `grouped_column` を作る。

| 操作 | 結果の並び |
| --- | --- |
| `g.summary` | 群ごとの件数、平均、母標準偏差 `psd`、最小、四分位点、最大を各列にまとめたレコード |
| `g.summarize f`、`g.mean`、`g.median`、`g.sd` | `levels` と、群ごとに 1 値の `values`。標本標準偏差には各群に 2 件以上必要 |
| `g.broadcast f`、`broadcast_by f keys values` | 各群の要約を群内の全行に配り、元の行順で返す |
| `g.transform f`、`transform_by f keys values` | 各群の値を元の出現順で f に渡し、各要素を元の行位置へ戻す。群の長さが変わる関数は使えない |
| `g.rank`、`g.center`、`g.zscore` | 群内順位、群平均からの差、群内の標本標準偏差による標準化。いずれも元の行順 |

上の例では B の 3 件に 3、2、1、A の 3 件に 1.5、1.5、3 の順位が付く。
`g.rank` はこれを元の順に並べて `[3,1.5,2,1.5,1,3]` とする。

## 学習行で変換を決める　`std::stats::features`

```yulang
use std::stats::features::*
use std::stats::methods::*

my train = [[1,3,1],[2,2,5],[4,7,3],[8,1,7],[9,7,2],[8,9,5]]
my test = [[4,6,3],[6,5,4]]
my pipeline = train.fit_pipeline z_scaler (pca_transform 2)
my scores = pipeline.transform test
say scores
say: pipeline.inverse_transform scores
```

`std::stats::methods` の `FeatureEngineering` と `Transformer` を開いた例。
`fit_pipeline first second train` は学習行から第 1 段を推定し、変換後の学習行から第 2 段を
推定する。既に当てはめた変換を順に適用するなら `chain_steps step1 step2`。
`transform step rows` で変換し、`inverse_transform step rows` では逆の順で戻す。
`reconstruct step rows` はこの 2 操作を続けて適用する。変換には関数が含まれるので、
表示には `.inputs`、`.outputs` や変換後の値を使う。

- `z_scaler` は平均と母標準偏差、`robust_scaler` は中央値と四分位範囲、`minmax_scaler` は
  最小値と範囲を `centers` と `scales` に保持する。`fit_scaler location spread rows` で
  列ごとの中心と尺度を自由に選べる。尺度 0 は 1 とし、評価行の値を学習時の範囲に切り詰めない。
  定数列を拒否する従来の `standardizer` も使える。そちらは `inverse_standardize fit rows` で戻す。
- `truncate_pca k fit` は学習済みの `pca` から先頭 k 成分を取り出す。`pca_transform k rows`
  は学習と切り出しを続けて行う。`explained_ratio` は元の総分散に対する割合で、
  `retained_components target fit` は累積寄与率が目標に達する最小成分数を返す。
  `inverse_pca fit scores` は座標を元の変数の空間へ戻す。成分数を減らした場合は
  残した主成分の張る空間への射影に平均を加えた近似となる。
- `normalize_rows` は 1 行ごとにユークリッドノルムを 1 に揃える。ゼロ行はそのまま残す。
- `polynomial_features degree rows` は元の列と指定次数までの積を返す。
  `interaction_features` は同じ列を 2 回以上含む積を除く。定数項は付けない。
  再利用する場合は `polynomial_map` または `interaction_map` の `terms` で積に使う列番号を
  次数順・辞書順に確認できる。逆変換では先頭の元の列を取り出す。列数は次数に応じて急増する。
- `quantile_breaks k train` は列を k 分割する内側の分位点を返す。`bucketize bounds xs` は
  各 x 以下の境界の個数、`bucketize_right bounds xs` は x 未満の境界の個数を返す。
  境界は昇順、重複可。重複すると空の区間ができる。評価データにも学習時の境界を使う。

### 自作の変換

`feature_map inputs outputs forward backward` には列数と 1 行の変換・復元を渡す。
各段の入出力で幅と有限値を検査する。`backward` が逆写像になるかは変換の性質による。

```yulang
use std::stats::features::*
use std::stats::methods::*

my scale = [[1,7],[5,7]].minmax_scaler
my expand = feature_map 2 3 (\x -> [x[0],x[1],2*x[1]]) (\x -> [x[0],x[1]])
my pipe = scale.chain_steps expand
say: pipe.transform [[9,8]]
say: pipe.reconstruct [[9,8]]
```

[表をまたいで前処理する例](features.yu)も参照。
