# ベイズ線形回帰

## 正規・逆ガンマ事前分布と逐次更新　`std::stats::bayes_lm`

[データを分けて学習する例](bayes_lm.yu)。
`bayes_lm strength shape scale rows y` は切片を自動で加える。
誤差分散 σ² は形状 `shape`、尺度 `scale` の逆ガンマ分布、
係数の条件付き事前分布は平均 0、共分散 σ² I / `strength` の正規分布。
切片も同じ事前分布に含む。ハイパーパラメータはすべて正とする。

```yulang
use std::stats::bayes_lm::*
use std::stats::methods::*

my x = [[1],[2],[3],[4]]
my fit = x.bayes_lm 1 2 1 [1,2,4,3]
say fit.summary
say: fit.credible 0.95
say: fit.mean_interval 0.95 [[2],[5]]
say: fit.predict_interval 0.95 [[2],[5]]
```

`linear_prior center covariance shape scale` は係数の中心と、σ² を掛ける前の
正定値行列を指定する。先頭が切片。`update_bayes_lm prior rows y` または
`prior.update rows y` で観測を追加する。戻り値はどちらも `bayes_linear_model`。
`log_evidence` は最初の事前分布に対する全観測の対数周辺尤度。
`basis` は係数の条件付き共分散を σ² で割った行列の平方根因子で、
`basis` とその転置の積で元の行列を得る。観測を分けても当てはめ値を取り出せるよう、
過去の行と応答も保持する。

```yulang
use std::stats::bayes_lm::*
use std::stats::methods::*

my p = [1,0].linear_prior [[4,0],[0,1]] 2 1
my a = p.update [[0],[1],[2]] [1.0,1.8,2.7]
my b = a.update [[3],[4],[5]] [2.5,4.2,4.8]
say b.log_evidence
say: (b.coefficient_law 1).sf 0
say: (b.predictive [6]).interval 0.9
say: (b.draw 27 12).coefficients.posterior_summary 0.9
```

`credible_coefficients`（`.credible`）、`credible_mean`（`.mean_interval`）、
`posterior_interval`（`.predict_interval`）の順に、係数、平均応答、新たな観測の
等裾区間を得る。最後の区間だけが新たな誤差を含む。区間の `scale` は自由度
`df = 2 * shape` の t 分布の尺度。`posterior_vcov`（`.vcov`）と
`CoefficientModel` の標準偏差は事後の `shape > 1` が必要。
`.predict` は位置母数を返す。平均が存在するのは `shape > 0.5` のとき。
`coefficient_posterior j fit`（`fit.coefficient_law j`）、`.mean_law row`、
`.predictive row`、`.variance_law` はそれぞれの周辺分布を返す。

`draw_coefficients seed n fit` は分散と係数を組にして n 組引く。
`posterior_predict seed n fit rows` はさらに `predictions` に反復を行、予測点を列として
新しい応答を返す。同一反復内の点は分散と係数を共有し、誤差はそれぞれ独立に引く。
`.seed` で次の反復に続けられる。`std::stats::methods` の `BayesianRegression` が
行列からの当てはめと事前分布の作成を受け持つ。
