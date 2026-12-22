# 移動統計と時系列の予測

## 窓を値として使う　`std::stats::series`

```yulang
use std::stats::*
use std::stats::methods::*

my x = [10,15,12,9,10,18,16,12,15,20,17,13]
my w = x.window 4
say (w.mean, w.sd, w.quantile 0.75)
say: w.apply iqr
say: x.ewm_mean 0.3
```

`window k xs` は窓幅と列を持つ `moving_window` を作る。幅 k の完全な窓だけを計算し、
出力の先頭は入力の添字 k − 1 に対応する。k が列より長いときは空の列。`.apply f` には
窓の値を古い順に渡す。専用の計算には次のメソッドを使える。

| 窓のメソッド | 関数 |
| --- | --- |
| `w.mean`、`w.sum`、`w.sd`、`w.median` | `rolling_mean`、`rolling_sum`、`rolling_sd`、`rolling_median` |
| `w.minimum`、`w.maximum`、`w.variance` | `rolling_min`、`rolling_max`、`rolling_variance` |
| `w.quantile p` | `rolling_quantile k p xs`。列全体の `quantile` と同じ線形補間 |
| `w.covariance y`、`w.pearson y` | `rolling_covariance k xs y`、`rolling_correlation k xs y` |
| `w.slope y` | `rolling_slope k xs y`。切片を含む y の x に対する回帰の傾き |

### 移動・累積・指数加重　`std::stats::sliding`

上表の 2 行目以降の関数を公開する。標本分散・標本標準偏差・標本共分散は分母 k − 1。
窓に 2 点以上必要で、定数列の相関や説明変数が一定の傾きは計算できない。窓が不成立の行を
黙って読み飛ばすと他の列と位置がずれるため、定義できない完全な窓があれば実行を止める。

- `expanding_mean` は先頭から各時点までの平均。`expanding_variance`、`expanding_sd`、
  `expanding_covariance`、`expanding_correlation` は最初の 2 点から順に計算する。
- `ewm_mean alpha xs` は新しい観測から順に 1、1 − α、(1 − α)²、… を重みとし、
  その時点までの重みの和で割る。`ewma alpha xs` は先頭値からの再帰平滑で初期の値が異なる。
- `ewm_variance`、`ewm_sd`、`ewm_covariance`、`ewm_correlation` も正規化した指数重みを使う。
  2 点目から返す。分散・共分散は重みの和を W、二乗和を S とすると、重み付き偏差積和を
  W − S/W で割る。α は 0 より大きく 1 未満。指数加重平均だけは 1 も使える。

移動分散・共分散では隣接する区間の集計を合成する。移動最小・最大は候補の添字だけを
両端から更新する。移動分位点は初めに列を整列し、窓内の順位ごとの件数を木で管理する。
任意の `.apply f` では関数ごとに窓全体を受け取る。

## 季節分解と指数平滑　`std::stats::smoothing`

```yulang
use std::stats::methods::*

my x = [10,15,12,9,10,18,16,12,15,20,17,13]
my d = x.decompose 4
say (d.offset,d.pattern,d.trend)
my fit = x.holt_winters 4 0.3 0.2 0.4
say: fit.forecast 4
my updated = fit.update_smoothing [14,22]
say (updated.start, updated.fitted, updated.forecast 4)
```

`decompose period xs` は加法、`decompose_multiplicative` は乗法の古典的季節分解。
等間隔の観測と 2 周期以上の長さを必要とする。乗法では各観測を正とする。
`pattern` は 1 周期の季節成分、`seasonal` はその繰り返し、`adjusted` は季節調整済み系列。
`trend` と `residuals` は中央移動平均が取れる範囲で、元の添字 `offset` から始まる。
偶数周期は隣り合う 2 個の移動平均の平均を使う。

| 推定 | 初期化 |
| --- | --- |
| `ses alpha xs` | 単純指数平滑。初期水準は先頭の値 |
| `holt alpha beta xs` | 直線傾向を含める。2 点目の値と最初の差から開始 |
| `holt_winters period alpha beta gamma xs` | 加法の季節項を含める。最初の 2 周期で分解し、トレンドの直線を初期値とする |
| `holt_winters_multiplicative` | 同じ引数順で乗法の季節項を含める。正の観測と正の推定水準が必要 |

平滑化係数は 0 以上 1 以下の指定値を使う。係数の自動最適化は行わない。季節モデルは
初期化に 2 周期を使い、当てはめ系列は 2 周期目から始まる。初期化に含めた期間の
残差を未知データに対する評価に使わない。

`smoothing_model` の `.summary` に観測総数 `n`、直近の当てはめの先頭添字 `start`、
水準 `level`、傾向 `trend`、次回からの季節成分 `seasonal`、残差平方和 `sse` を含む。
`update_smoothing fit xs` は新しく到着した観測だけを渡す。更新後の `fitted`、`residuals`、
`sse` は今回の追加分について返し、過去の全観測を保持しない。

`forecast horizon model` は `Forecaster` の `forecast_at` に 1 から horizon までを渡す。
次のような自作の予測式も同じ呼び方にできる。

```yulang
use std::stats::methods::*
use std::stats::smoothing::*

struct drift {base:float, rate:float} with:
    impl Forecaster:
        pub d.forecast_at h = d.base+h*d.rate
my fit = drift {base:4,rate:1.5}
say: fit.forecast 4
```

[一連の例](windows.yu)と[従来の自己回帰の例](time_series.yu)も参照。
