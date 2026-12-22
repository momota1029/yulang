# 回帰の診断と正則化

[基本の回帰と予測](README.md#回帰と評価) ／ [実行例](regression.yu) ／ [分割の選択](preparation.md)

## 回帰診断　`std::stats::diagnostics`

`lm` または `weighted_lm` の結果を使う。`rows` には訓練に使った説明変数を元の行順で渡す。
予測値と保存済みの当てはめの照合は、同じ予測値を持つ異なる行まで識別できるわけではない。
`RegressionDiagnostics` のメソッドを使うと推定結果をドットの左に置ける。

```yulang
use std::stats::methods::*

my x = [[1],[2],[3],[4]]
my m = x.lm [2,3,5,6]
my d = m.influence x
say (d.leverage, d.cooks_distance)
say (m.leave_one_out x).predictions
say: m.linear_contrast 0.95 4.0 [1,2.5]
```

| 関数 | 返り値 |
| --- | --- |
| `leverage fit rows` | てこ比。重みを含む射影行列の対角成分 |
| `influence fit rows` | `leverage`、内部スチューデント化残差 `standardized`、Cook 距離 `cooks_distance` |
| `studentized fit rows` | 各行を除いた分散でスチューデント化した `residuals`、`dffits`、除外時の残差標準偏差 `sigma` |
| `leave_one_out fit rows` | 各行を一つずつ除いたときの、その行の `predictions` と `residuals`、重み付き残差平方和 `press`、元の `leverage` |
| `vif fit rows` | 切片を除く説明変数の分散拡大係数。説明変数の入力順 |
| `linear_contrast level null c fit` | 係数の線形結合の推定値、標準誤差、指定した帰無値に対する両側 t 検定と信頼区間。`c` の先頭は切片の重み |
| `lm_information fit` | 正規誤差の最大対数尤度 `log_likelihood`、分散を含む `parameters`、`aic`、`bic` と `aicc`。標本数がパラメータ数 + 1 以下なら `aicc` は `nil` |

重みは誤差分散の逆数に比例する値。削除後にランクを保てない場合、削除診断は停止する。
`studentized` は削除前の残差自由度が 2 以上で、削除後にも正の残差分散が必要になる。
観測の影響が大きいことだけを理由に自動的に行を削除する操作はない。

### 係数の分散と相関を扱う

```yulang
use std::stats::methods::*

my x = [[1],[2],[3],[4],[5],[6]]
my fit = x.lm [2,3,5,6,8,9]
my group = ["A","A","B","B","C","C"]
say (fit.hc3_table 0.95 x).stderr
say (fit.cluster_table 0.95 group x).stderr
my cov = fit.hac_vcov 1 x
say: fit.covariance_table 0.95 fit.df cov
```

- 不均一分散に頑健な共分散行列は `hc0_vcov fit rows` が補正なし、
  `hc1_vcov` が件数と残差自由度の比で補正する。`hc2_vcov`、`hc3_vcov` は
  各行の寄与をてこ比 `h` を使ってそれぞれ `1-h`、`(1-h)²` で割る。
  `hc0_table level fit rows`、`hc1_table`、`hc2_table`、`hc3_table` は
  残差自由度で t 検定を行う。既存の `robust_vcov` と `robust_table` も利用できる。
- `cluster_vcov keys fit rows` は同じ文字列キーの寄与をまとめた一方向のクラスタ共分散。
  群数を `G`、件数を `n`、切片を含む係数数を `p` として `G/(G-1) × (n-1)/(n-p)` で補正する。
  `{vcov,groups,df}` の `df` は `G-1`。`cluster_table level keys fit rows` はこの自由度で t 検定を行う。
- `hac_vcov lag fit rows` は観測順に等間隔で並ぶ時系列を想定し、最大ラグまで Bartlett の重みを使う。
  小標本補正は行わない。ラグ 0 では HC0 に一致する。
- `covariance_table level df fit matrix` は指定した行列と自由度で係数表を作る。
  上記の t 検定と区間は分散推定法に応じた近似であり、小標本や少数の群では特に注意が要る。

## 正則化　`std::stats::regularized`

説明変数の行列と目的変数を渡す。どのモデルも切片を含み、切片に罰則を課さない。
`alpha` は正の有限値。`ratio` は 0 以上 1 以下。`RSS` を残差平方和、`n` を観測数、
`b` を切片以外の係数ベクトルとすると、目的関数は次のようになる。

| 関数 | 最小化する量 |
| --- | --- |
| `ridge alpha rows y` | `RSS + alpha × ‖b‖₂²` |
| `lasso alpha rows y` | `RSS/(2n) + alpha × ‖b‖₁` |
| `elastic_net alpha ratio rows y` | `RSS/(2n) + alpha × (ratio × ‖b‖₁ + (1-ratio) × ‖b‖₂²/2)` |

`ratio` が 0 なら `ridge (n*alpha) rows y`、1 なら `lasso alpha rows y` と同じ規約になる。
罰則は入力の単位でかかる。標準化したいときは訓練行から `standardizer` を推定し、
訓練・評価の両方に適用する。`lasso_alpha_max rows y` は切片以外をすべて 0 とする解が
最適になる最小の罰則係数。

```yulang
use std::stats::methods::*

my x = [[1,0],[2,2],[3,1],[4,0],[5,0],[6,4]]
my y = [2,3,5,6,8,9]
my m = x.elastic_net 0.2 0.7 y
say (m.coefficients, m.converged, m.violation)
my best = x.ridge_cv [0.01,0.2,1.5] [0,1,2,0,1,2] y
say (best.alpha, best.mean_mse)
say: best.model.predict [[7,1]]
```

`Regularization` のメソッドからでも、関数からでも `coefficients`、`fitted`、`residuals` と
`predict` 用の座標を持つ推定結果が得られる。`ridge` は QR 分解を使い、
`lasso` と `ratio > 0` の `elastic_net` は座標降下法を使う。
`elastic_net_control limit tolerance alpha ratio rows y` で反復回数と許容値を指定できる。
既定値は 2000 回と `1e-10`。`violation` は計算座標での最適性条件の最大違反量を初期値で割った値。
`converged` と `iterations` を確認する。通常の最小二乗法の係数検定や削除診断はこの結果には使わない。

`ridge_cv alphas ids rows y`、`lasso_cv alphas ids rows y`、`elastic_net_cv ratio alphas ids rows y` は
候補ごとに同じ分割 `ids` を使う。`fold_mse` は候補順、各候補内では分割番号順。
各分割の MSE の単純平均 `mean_mse` が最小の候補を選ぶ。同点なら先の候補を使う。
返り値の `alpha` は選択値、`index` はその位置、`model` は全行での再推定結果。
未収束の候補があれば停止する。選択後の性能を推定するには、この選択に使わなかった評価行を用意する。
