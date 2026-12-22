# 共分散の推定と平均ベクトルの検定

[分析の手順に戻る](README.md) ・ [実行例](covariance.yu)

## 共分散と偏相関　`std::stats::covariance`

`std::stats::methods` の `CovarianceAnalysis` では、観測を行、変量を列に並べた行列を使う。
`rows.covariance_matrix` は分母を `n-1` とする標本共分散、
`rows.empirical_covariance` は分母を `n` とする最尤推定の共分散。
`s.cov_to_cor` は分散が正の共分散行列 `s` を相関行列に変換する。

```yulang
use std::stats::methods::*

my x = [[1,2,1],[3,3,2],[2,6,2],[5,4,3],[7,8,6],[0,4,1]]
say: x.correlation_matrix
say: x.precision_matrix
say: x.partial_correlations
```

`precision_matrix` は標本共分散の逆行列。`partial_correlations` の非対角成分は
残りの全列を調整した偏相関で、精度行列 P の `-P[i,j]/sqrt(P[i,i]*P[j,j])` に等しい。
どちらも標本共分散が正定値であることを要する。

### 列の数が多いとき

`s.shrunk_covariance w` は `s` と「対角が分散の平均で他は 0」の行列を
重み `1-w` と `w` で足し合わせる。`w` は 0 以上 1 以下。
`rows.ledoit_wolf` と `rows.oas` は分母 `n` の共分散をもとにこの重みを推定し、
列平均 `location`、推定後の `covariance`、重み `shrinkage` を返す。

```yulang
use std::stats::methods::*

my data = [[1,2,3,4],[0,2,1,4],[2,4,3,2]]
my fitted = data.oas
say (fitted.shrinkage, fitted.covariance)
say: data.mahalanobis fitted.location fitted.covariance
```

観測数が列数を下回っても、正の重みと正の平均分散があれば縮小後の行列は正定値になる。
すべての行が同じ場合は縮小後も零行列となる。変量の単位を変えると結果が変わるため、
単位をそろえたい場合は訓練時の [z_scaler](features.md) を先に使う。

### Hotelling の T²

```yulang
use std::stats::methods::*

my x = [[1,2],[3,3],[2,6],[5,4],[7,8],[0,4]]
my y = [[1,3],[3,4],[2,3],[3,6],[5,8],[1,4]]
my fit = x.hotelling_test [1,3]
say (fit.t_squared, fit.statistic, fit.df1, fit.df2, fit.p_value)
say: fit.hotelling_region 0.95
say: fit.hotelling_contrast 0.95 [1,-1]
say: x.paired_hotelling y
say: x.two_sample_hotelling y
```

`hotelling_test target rows` は平均ベクトルが `target` と等しいという仮説、
`paired_hotelling x y` は行ごとの差 `x-y` の平均がゼロという仮説を検定する。
`two_sample_hotelling x y` は独立な 2 標本の母平均ベクトルの差を、共分散が共通という
仮定の下で検定する。独立な観測と多変量正規性を仮定し、対応ありの場合は差に適用する。

結果の `estimate` は推定した平均または平均差、`covariance` はその推定量の共分散。
`t_squared` が T²、`statistic` は F 統計量、`df1` と `df2` が自由度。
`hotelling_region` は信頼楕円体を各軸に射影した同時信頼区間を返す。
`hotelling_contrast` は同じ楕円体を指定した方向に射影する。
上の `[1,-1]` なら 2 変量の平均の差の区間となる。
分散の推定に必要な自由度が足りない場合や共分散が特異な場合、これらの検定は停止する。
