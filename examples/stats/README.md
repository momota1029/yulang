# Yulang で統計解析を始める

`std::stats` は数値列から集計・検定・予測までを Yulang で書いたライブラリ。
ライブラリは CLI と Playground に同梱される。Python や R は
[参照値と比較する検査](../../tools/stats/compare.py)や実データの準備にだけ使う。
参照環境と照合範囲は[初回の統合検査](../../notes/verification/2026-12-22-statistics-integration.md)と
[統計モデル・表データ・YuMark の検査](../../notes/verification/2026-12-22-statistics-models.md)を参照。

行列と注釈を対応させる [`std::bioc` の手引き](../bioc/README.md)と、
特徴量を行に並べる [PCAtools 形式の PCA](../bioc/pcatools.md)も利用できる。

```yulang
use std::stats::*
use std::stats::infer::*

my x = [8, 5, 11, 12, 3, 9, 27, 5]
say: x | describe
say: x | quantile 0.9
my result = x | t_test 6
say (result.estimate, result.p_value)
say: t_interval 0.95 result
```

`use std::stats::*` で記述統計と順序統計を読み込む。検定やモデルは必要なモジュールを
`use std::stats::infer::*` のように追加する。
上の例の `x | quantile 0.9` と `quantile 0.9 x` は同じ計算になる。

必要な関数だけを選ぶこともできる。次の例では `mean` を `average` という名前で、
`median` を元の名前で読み込む。出力は `(5.0, 3.0)` になる。

```yulang
use std::stats::{mean as average, median}

my x = [2,3,10]
say (average x,median x)
```

## メソッドと自作の列　`std::stats::methods`

`use std::stats::methods::*` を書いたファイルでは `xs.mean` のように呼べる。
`xs | mean` と `mean xs` はこれまで通り `use std::stats::*` から使える。
メソッドの中で呼ぶ関数は定義元で決まるので、手元に同名の関数があっても計算は変わらない。
`xs.describe.mean` の最後の `mean` は要約レコードの欄。

```yulang
use std::stats::methods::*

my y = [2,3,5,6]
my rows = [[1],[2],[3],[4]]
my fit = rows.lm y
say (y.mean, y.quantile 0.75, y.rolling_mean 2)
say: fit.predict [[5],[6]]
say (fit.lm_summary.r_squared, y.rmse fit.fitted)
say: fit.prediction_interval 0.95 [[5]]
```

統計量は数値列、推定は行列、予測は推定結果、指標は観測値をドットの左に置く。
各メソッドは元の関数を呼ぶ。以下は[既定メソッドの一覧](../../lib/std/stats/methods.yu)からの抜粋。
関数を引数に渡す場合は `mean` などの定義元も開く。
[回帰の標準誤差](regression.md)の `hc3_table`、[同時刻の生存イベント](cox.md)の `coxph_breslow`、
[階層クラスタリング](clustering.md)の `hclust_ward` のように、計算法を関数名で選べる。

| role | 呼び出し例 |
| --- | --- |
| `Statistics` | `xs.sd`、`xs.weighted_mean w`、`xs.pearson ys`、`xs.summarize_by median keys` |
| `WeightedStatistics` | `xs.weighted_variance w`、`xs.frequency_variance counts` |
| `CovarianceAnalysis` | `rows.weighted_correlation_matrix w`、`rows.frequency_covariance_matrix counts` |
| `DataSelection` | `table.numeric_column_at 0`、`rows.select mask`、`xs.gather ids`、`keys.counts` |
| `TimeSeries` | `xs.diff 1`、`xs.acf 3`、`xs.rolling 5 median`、`xs.ar_fit 2` |
| `Resampling` | `xs.shuffle seed`、`xs.bootstrap seed 500 median` |
| `Inference` | `xs.welch_t ys`、`result.t_interval 0.95`、`ps.holm`、`times.kaplan_meier events` |
| `Fit` | `rows.lm y`、`rows.logistic 50 y`、`rows.pca` |
| `FittedModel` | `fit.predict rows`、`fit.predict_probability rows`、`fit.project_pca rows` |
| `DistributionFitting`、`InformationCriteria` | `xs.fit_gamma`、`model.aicc`、`[a.aic,b.aic].akaike_weights` |
| `TableOperations`、`ModelFrames` | `table.model_frame 0 [1] [2]`、`sample.fit_frame lm` |
| `TableOperations`、`PairwiseStatistics` | `table.numeric_columns_at [0,1,3]`、`cols.pairwise_spearman` |
| `ModelReports` | `fit.as_estimates`、`fit.as_fitted y` |
| `RegressionDiagnostics` | `fit.hc3_table 0.95 rows`、`fit.hc3_vcov rows` |
| `LabelResponses` | `table.label_frame 0 [1] [2]`、`sample.fit_labels (multinomial_logit 100)` |
| `CountResponses` | `table.trial_frame 0 1 [2] []`、`table.exposure_frame 0 1 [2] []` |
| `GeneralizedRegression`、`RobustRegression` | `rows.binomial_glm 60 hits totals`、`rows.quantile_fit 80 0.5 y` |
| `MixedRegression`、`PanelAnalysis` | `rows.random_intercept_slope ids x y`、`rows.fixed_effects ids y` |
| `StationarityTests`、`ArimaAnalysis` | `xs.adf_aic 8`、`xs.kpss_auto`、`xs.arima_fit 1 1 0` |
| `PosteriorSampling`、`NumericalIntegration` | `chains.chain_diagnostics`、`law.expected_value loss` |
| `Evaluation` | `y.mae fitted`、`y.roc_auc scores`、`y.binary_report 0.5 scores` |

### 手元の型に `Observations` を実装する

`nobs` は非負の件数、`observation i` は 0 から `nobs-1` までの各位置の値を返す。
`list int` と `list float` には実装がある。自作型にも同じ二つのメソッドを定義すると、
`stream_summary` はリストを作らず件数・平均・分散を順に更新する。
`observations` は同じ順で `list float` を一度作る。中央値など、値を並べ替える処理に使える。

```yulang
use std::stats::methods::*

struct meter {raw:list int, scale:float} with:
    impl Observations:
        pub m.nobs = builtin::length m.raw
        pub m.observation i = m.raw[i]*m.scale

my x = meter {raw:[25,15,20], scale:0.1}
say (x.stream_summary.mean, x.observations.median)
```

## 分析の手順

測定値と群の組合せから、群ごとに傾きの異なる直線を当てはめる例を示す。
表の列は左から 0、1、2 と数える。`model_frame` が数値列とカテゴリ列をそろえ、
`interact` が両者の積を加える。`fit` の引数には推定を行う関数を渡す。

```yulang
use std::stats::methods::*
use std::stats::model::*

my t = [["y","x","group"],["3","0","A"],["1","0","B"],
         ["5","1","A"],["4","1","B"],["7","2","A"],["7","2","B"]]
my sample = (t.model_frame 0 [1] [2]).interact 1 2
my fit = sample.fit lm
say fit.coefficients
say: sample.aligned fit.fitted
```

係数は順に、群 A の切片と傾き、群 B と A の切片の差と傾きの差である。
この例では群 A が `3 + 2x`、群 B が `1 + 3x` になる。
[別の表を予測する例](model_data.md)では、欠測を含む行や列順の違いも扱う。

### 表からモデルを作る

- [型付きの表・グループ集計・複数列での結合と予測](dataframe.md) ― `dataframe`、`frame_groups`、`frame_join`、`frame_reshape`、`frame_model`、`frame_responses`
- [前後の行を比べる](dataframe.md#前後の行を比べる) ／ [同じグループの行を比べる](dataframe.md#グループごとに前後の行を比べる) ― `lag`、`lead`、`row_diff`、`changed`
- [連続した区間に分ける](dataframe.md#同じ値が続いた区間ごとに集計する) ／ [群の端を取り出す](dataframe.md#群や区間の先頭と末尾を取り出す) ― `runs`、`split_before`、`first_rows`、`last_rows`
- [列全体の累計](dataframe.md#その行までの合計や平均を求める) ／ [群や区間ごとの累計](dataframe.md#群や区間ごとに累計を取り直す) ― `running_sum`、`running_mean`、`scan_present`
- [欠損の長さと補間](dataframe.md#欠損の長さを測って値を補う) ／ [群や区間の中での補完](dataframe.md#群や区間の中で欠損を補う) ― `gap_size`、`carry_forward`、`carry_backward`、`interpolate_at`
- [表の結合・縦横変換・欠損補完・交差検証](preparation.md) ― `frame`、`missing`、`validation`
- [列の組ごとに欠測を除き、件数と相関を求める](preparation.md#列の組ごとに欠測を除く) ― `missing`
- [列位置からモデルを組み立てて予測する](model_data.md) ― `model_data`
- [表の件数、観測時間、成功数と試行数をそろえる](responses.md) ― `responses`
- [対比・交互作用と推定結果](design.md) ― `design`、`estimates`
- [群内の順位と集計・前処理の合成・PCA の復元](features.md) ― `group`、`features`
- [予測モデルと前処理の合成・区間の校正・変数の重要度](prediction.md) ― `prediction`

### 回帰とモデル診断

- [一般化線形モデルとオフセット](glm.md) ― `glm`
- [多項ロジットと順序回帰](categorical.md) ― `categorical`
- [切片なしの最小二乗法と重み付き推定](origin.md) ― `origin`
- [回帰診断・ロバスト標準誤差・正則化回帰](regression.md) ― `diagnostics`、`regularized`
- [分散、系列相関、予測力と構造変化の検定](model_tests.md) ― `model_tests`
- [外れ値に強い回帰と分位点回帰](robust_regression.md) ― `robust_regression`
- [自分で書いた関数に曲線を当てはめる](nonlinear.md) ― `nonlinear`
- [直交多項式、スプラインと傾きの区間](splines.md) ― `splines`

### 群の比較と反復観測

- [群の比較・効果量・同等性・比率の区間](effects.md) ― `posthoc`、`effects`、`adjust`
- [分散分析・共分散分析・反復測定](anova.md) ― `anova`
- [群平均の多重比較と同時信頼区間](comparisons.md) ― `comparisons`
- [ランダム切片とランダム傾き](mixed.md) ― `mixed`
- [ランダム切片と傾きの同時推定](random_coefficients.md) ― `random_coefficients`
- [パネル回帰と個体・時点の固定効果](panel.md) ― `panel`
- [検出力・標本数・非心分布](power.md) ― `power`、`noncentral`

### 分類と多変量解析

- [分類・近傍回帰・しきい値選択・確率の校正](classification.md) ― `learners`、`classification`、`metrics`
- [相対重みと反復回数で分散・共分散を求める](covariance.md) ― `weights`、`covariance`
- [共分散の縮小推定・偏相関・Hotelling の検定](covariance.md) ― `covariance`
- [多変量正規分布・多変量 t 分布・線形と二次の判別分析](vectors.md) ― `vectors`、`discriminant`
- [距離・階層クラスタ・DBSCAN と評価指標](clustering.md) ― `distance`、`cluster`、`partitions`
- [数量、カテゴリ、真偽値が混じった表で施設を比べる](gower.md) ― `gower` の重みと欠損の扱い
- [距離から点の配置を求める](ordination.md) ― `ordination` の主座標分析、代表点の選択と指定した行の投影
- [群を代表する観測を選ぶ](medoids.md) ― `medoids` の PAM と CLARA
- [群数を変えてまとまり方を比べる](gap.md) ― `gap` の参照標本と群数の選択

### 時系列と予測

- [移動統計・指数加重・季節分解と予測](windows.md) ― `series`、`sliding`、`smoothing`
- [単位根と定常性の検定](stationarity.md) ― `stationarity`
- [ARIMA の推定・次数選択・予測区間](arima.md) ― `arima`
- [状態空間モデルとカルマン平滑化](kalman.md) ― `kalman`

### 確率分布と推定

- [分布の最尤推定・モデル比較・再推定を含む適合度検定](fitting.md) ― `fitting`、`count_fitting`、`gof`
- [Q–Q 図・P–P 図の座標・連続分布の適合度・正規性検定](gof.md) ― `gof`、`normality`
- [ブートストラップ区間と並べ替え検定](resampling.md) ― `sample`、`resampling`
- [逐次ベイズ更新と事後予測](bayes.md) ― `bayes`
- [ベイズ線形回帰と逐次更新](bayes_lm.md) ― `bayes_lm`
- [事後標本と連鎖の診断](mcmc.md) ― `mcmc`

### 因果推論と生存時間

- [処置効果、共変量バランス、差の差](causal.md) ― `causal`
- [操作変数と二段階最小二乗法](iv.md) ― `iv`
- [生存曲線・制限平均生存時間・競合リスク](survival.md) ― `survival`
- [Cox 比例ハザード回帰と正定値行列の計算](cox.md) ― `cox`、`matrix`
- [実対称行列の固有値、階数と最小ノルム解](spectral.md) ― `spectral`

### 計算と作図

- [数値微分・デルタ法・求根と最適化](optimize.md) ― `calculus`、`optimize`
- [曲線の面積と期待値](integration.md) ― `integration`
- [ヒストグラム、箱ひげ図、Q–Q 図の計算値](plot_data.md) ― `plot_data`
- [YuMark の統計図と PDF 原稿](../yumark_statistics/README.md) ― `std::mark::stats`

## Python や R の処理を探す

表の右端は `std::stats` に続けるモジュール名。例えば `group` は `use std::stats::group::*` で開く。
`rows` は 1 行 1 観測で、切片の列を含まない。`ids` はグループ番号、`levels` は応答の水準の順序を表す。
各行は同じ目的の処理を探すための入口である。引数の順序、推定法、既定値、戻り値は各ガイドを参照。

| Python・R での操作 | Yulang での書き方 | 追加モジュール |
| --- | --- | --- |
| `np.std(x)` / `sd(x)` | `psd x` / `sd x` | なし |
| `np.quantile(x, [0.1, 0.9])` | `quantiles [0.1,0.9] x` | なし |
| `cor(x, y, method="spearman")` | `spearman x y` | なし |
| `DataFrame.corr(method="spearman")` | `pairwise_spearman (numeric_columns_at ids t)` | [missing](preparation.md#列の組ごとに欠測を除く) |
| `s.shift(1)` / `s.shift(-1)` | `s.lag 1` / `s.lead 1` | [dataframe](dataframe.md#前後の行を比べる) |
| 数値列の `s.diff(1)` | `s.row_diff 1` | [dataframe](dataframe.md#前後の行を比べる) |
| pandas の `pd.NA` を使う文字列で `s.ne(s.shift())` | `s.changed 1` | [dataframe](dataframe.md#前後の行を比べる) |
| `df.groupby("id", dropna=False)["x"].diff()` | `(d.grouped [0]).row_diff 1 x`（列 0 が `id`） | [frame_groups](dataframe.md#グループごとに前後の行を比べる) |
| R の data.table で `DT[, prev := shift(x), by = id]` | `(d.grouped [0]).lag 1 x` で `prev` の値を作る（列 0 が `id`） | [frame_groups](dataframe.md#グループごとに前後の行を比べる) |
| R の data.table で `rleid(state) - 1L` | `(d.runs [1]).codes`（列 1 が `state`） | [frame_groups](dataframe.md#同じ値が続いた区間ごとに集計する) |
| pandas の `g = df.groupby("id", dropna=False)`、`g.cumcount()` | `my g = d.grouped [0]` として `g.row_index`（列 0 が `id`） | [frame_groups](dataframe.md#群や区間の先頭と末尾を取り出す) |
| 上の `g.head(2)`、`g.tail(2)` | `g.first_rows 2`、`g.last_rows 2` | [frame_groups](dataframe.md#群や区間の先頭と末尾を取り出す) |
| 上の `g["x"].cumsum()`、`g["x"].cummin()`、`g["x"].cummax()` | `g.running_sum x`、`g.running_min x`、`g.running_max x` | [frame_groups](dataframe.md#群や区間ごとに累計を取り直す) |
| 上の `g["x"].ffill(limit=2)`、`g["x"].bfill()` | `g.carry_forward_limit 2 x`、`g.carry_backward x` | [frame_groups](dataframe.md#群や区間の中で欠損を補う) |
| R の data.table で数値列に `nafill(x, "locf")`、`nafill(x, "nocb")` | `x.carry_forward`、`x.carry_backward` | [dataframe](dataframe.md#欠損の長さを測って値を補う) |
| pandas の `x.interpolate(limit_area="inside")` | `x.interpolate_rows` | [dataframe](dataframe.md#欠損の長さを測って値を補う) |
| R の `approx(t, x, xout=t, rule=1)$y`（時刻が狭義単調増加、観測が 2 件以上） | `x.interpolate_at t` | [dataframe](dataframe.md#欠損の長さを測って値を補う) |
| `np.cov(x, aweights=w)` / `np.cov(x, fweights=n)` | `weighted_variance w x` / `frequency_variance n x` | [weights](covariance.md) |
| `matrixStats::weightedMedian(x,w)` / `matrixStats::weightedMad(x,w,constant=1)` | `weighted_median_r w x` / `weighted_mad_r w x` | [weights](covariance.md#同値の順序を-r-の-matrixstats-に合わせる) |
| `tapply(x, group, median)` 相当の群別中央値 | `summarize_by median keys x`。水準は初出順 | `group` |
| `x.rolling(7).mean().dropna()` | `rolling_mean 7 x` | `series` |
| `stats.norm.sf(x)` / `pnorm(x, lower.tail=FALSE)` | `snorm 0 1 x` | `dist` |
| `stats.gamma.fit(x, floc=0)` / `MASS::fitdistr(x, "gamma")` | `(fit_gamma x).parameters`。形状と率を返す | `fitting` |
| `MASS::fitdistr(x, "negative binomial")` | `(fit_negative_binomial x).parameters`。size と成功確率を返す | `count_fitting` |
| `AIC(fit)` / `BIC(fit)` | `aic fit` / `bic fit` | `fitting` |
| `stats.ttest_ind(x, y, equal_var=False)` / `t.test(x, y)` | `welch_t x y` | `infer` |
| `p.adjust(p, "BH")` | `benjamini_hochberg p` | `adjust` |
| `power.t.test(n=64,delta=0.5,strict=TRUE)` | `(two_sample_t_design 0.05 0.5 1).power_at 64` | `power` |
| `lm(y ~ x1 + x2)` | `lm (transpose [x1,x2]) y` | `model` と `multivariate` |
| `predict(fit, newdata, interval="prediction")` | `prediction_interval 0.95 fit rows` | `report` |
| `model.matrix` で数値と因子とその積を作る | `(add_interaction 1 2 (model_frame 0 [1] [2] t)).rows` | [model_data](model_data.md) |
| 観測時間や試行数の欠測も考慮して `glm` の入力を作る | `exposure_frame 0 3 [1] [2] t`、`trial_frame 0 4 [1] [2] t` | [responses](responses.md) |
| `glm` で成功数と試行数を使う二項回帰 | `binomial_glm 60 rows hits trials` | [glm](glm.md) |
| `glm` で観測時間を指定するポアソン回帰 | `poisson_exposure 60 time rows counts` | [glm](glm.md) |
| `MASS::glm.nb` で過分散を推定 | `glm_nb 60 rows counts` | [glm](glm.md) |
| `nnet::multinom` / `MASS::polr` のロジットモデル | `multinomial_logit 100 levels rows y` / `ordinal_logit 100 levels rows y` | [categorical](categorical.md) |
| `MASS::rlm` の Huber 回帰 / `QuantReg` の中央値回帰 | `huber_fit 100 rows y` / `quantile_fit 80 0.5 rows y` | [robust_regression](robust_regression.md) |
| `nls` / `scipy.optimize.curve_fit` | `nls 60 start curve rows y` | [nonlinear](nonlinear.md) |
| `anova_lm` で二元配置の平方和を比較 | `two_way_anova a b y` | [anova](anova.md) |
| `TukeyHSD` / `scipy.stats.tukey_hsd` | `tukey_hsd 0.95 groups`。異分散には `games_howell 0.95 groups` | [comparisons](comparisons.md) |
| `nlme::lme` のランダム切片と傾き | `random_intercept_slope ids x rows y` | [random_coefficients](random_coefficients.md) |
| `PanelOLS` で個体・時点の効果を除く | `two_way_fixed_effects ids time rows y` | [panel](panel.md) |
| `IV2SLS` の操作変数推定 | `iv_fit controls endogenous instruments y` | [iv](iv.md) |
| 交差適合を使った AIPW | `crossfit_aipw 60 folds rows treated y` | [causal](causal.md) |
| `coxph` の Efron 法 | `coxph_efron 60 rows times events` | [cox](cox.md) |
| `adfuller` の AIC 選択 / `kpss` の自動ラグ選択 | `adf_aic 8 xs` / `kpss_auto xs` | [stationarity](stationarity.md) |
| `arima` の条件付き平方和法で ARIMA(1,1,1) を推定 | `arima_fit 1 1 1 xs` | [arima](arima.md) |
| `KalmanSmooth` の局所水準モデル | `(local_level mean0 var0 process noise xs).smooth` | [kalman](kalman.md) |
| `arviz.rhat` と `arviz.ess` で連鎖を診断 | `chain_diagnostics chains` | [mcmc](mcmc.md) |
| `scipy.optimize.minimize` の BFGS | `bfgs_numeric 100 1.0e-8 f start` | [optimize](optimize.md) |
| `scipy.integrate.quad` / `integrate` | `integrate f lo hi` | [integration](integration.md) |

## 動く例

リポジトリ直下で実行する。ファイル入力を使わない例は同じ版の Playground でも動く。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
target/release/yulang run examples/stats/overview.yu
target/release/yulang run examples/stats/bootstrap.yu
target/release/yulang run examples/stats/resampling.yu
target/release/yulang run examples/stats/multivariate.yu
target/release/yulang run examples/stats/clustering.yu
target/release/yulang run examples/stats/medoids.yu
target/release/yulang run examples/stats/survival.yu
target/release/yulang run examples/stats/cox.yu
target/release/yulang run examples/stats/weights.yu
target/release/yulang run examples/stats/covariance.yu
target/release/yulang run examples/stats/vectors.yu
target/release/yulang run examples/stats/discriminant.yu
target/release/yulang run examples/stats/power.yu
target/release/yulang run examples/stats/cross_validation.yu
target/release/yulang run examples/stats/time_series.yu
target/release/yulang run examples/stats/windows.yu
target/release/yulang run examples/stats/fitting.yu
target/release/yulang run examples/stats/count_fitting.yu
target/release/yulang run examples/stats/gof.yu
target/release/yulang run examples/stats/normality.yu
target/release/yulang run examples/stats/small_samples.yu
target/release/yulang run examples/stats/methods.yu
target/release/yulang run examples/stats/design.yu
target/release/yulang run examples/stats/laws.yu
target/release/yulang run examples/stats/bayes.yu
target/release/yulang run examples/stats/pairs.yu
target/release/yulang run examples/stats/preparation.yu
target/release/yulang run examples/stats/dataframe.yu
target/release/yulang run examples/stats/derived_columns.yu
target/release/yulang run examples/stats/isolated_gaps.yu
target/release/yulang run examples/stats/meter_readings.yu
target/release/yulang run examples/stats/state_changes.yu
target/release/yulang run examples/stats/state_runs.yu
target/release/yulang run examples/stats/rainy_days.yu
target/release/yulang run examples/stats/sessions.yu
target/release/yulang run examples/stats/queue_lengths.yu
target/release/yulang run examples/stats/label_expiry.yu
target/release/yulang run examples/stats/next_departure.yu
target/release/yulang run examples/stats/irregular_readings.yu
target/release/yulang run examples/stats/short_gaps.yu
target/release/yulang run examples/stats/features.yu
target/release/yulang run examples/stats/glm.yu
target/release/yulang run examples/stats/anova.yu
target/release/yulang run examples/stats/mixed.yu
target/release/yulang run examples/stats/kalman.yu
target/release/yulang run examples/stats/arima.yu
target/release/yulang run examples/stats/mcmc.yu
target/release/yulang run examples/stats/bayes_lm.yu
target/release/yulang run examples/stats/causal.yu
target/release/yulang run examples/stats/iv.yu
target/release/yulang run examples/stats/plot_data.yu
target/release/yulang run examples/stats/splines.yu
target/release/yulang run examples/stats/origin.yu
target/release/yulang run examples/stats/stationarity.yu
target/release/yulang run examples/stats/model_tests.yu
target/release/yulang run examples/stats/panel.yu
target/release/yulang run examples/stats/optimize.yu
target/release/yulang run examples/stats/random_coefficients.yu
target/release/yulang run examples/stats/categorical.yu
target/release/yulang run examples/stats/model_data.yu
target/release/yulang run examples/stats/responses.yu
target/release/yulang run examples/stats/robust_regression.yu
target/release/yulang run examples/stats/nonlinear.yu
target/release/yulang run examples/stats/integration.yu
target/release/yulang run examples/stats/comparisons.yu
target/release/yulang run examples/stats/regression.yu
target/release/yulang run examples/stats/prediction.yu
target/release/yulang run examples/stats/classification.yu
target/release/yulang run examples/stats/effects.yu
target/release/yulang run examples/stats/fit.yu
```

| 例 | 読みどころ |
| --- | --- |
| [前後の測定値](overview.yu) | 8 行を群別に集計し、両方の値がある 7 対で平均差と信頼区間を求める |
| [待ち時間](bootstrap.yu) | 中央値を 500 回再標本化する。移動中央値、ジャックナイフ、分布関数の部分適用も試す |
| [区間と全配置の検定](resampling.yu) | 対応のある平均差の BCa 区間、連続する観測の再標本化、全配置の検定を使う |
| [多変量解析](multivariate.yu) | 訓練時の標準化と主成分を別の観測に適用し、クラスタを割り当てる |
| [クラスタの作成と評価](clustering.yu) | 行列から群を作って分割を比較する。自作の停車駅の型でも同じ処理を使う |
| [代表点の選択](medoids.yu) | 9 駅から窓口を置く駅を選び、標本を変えて分け方の安定性を調べる |
| [生存時間](survival.yu) | 同じ時刻にイベントと打ち切りがあるときのリスク集合を調べる |
| [Cox 回帰](cox.yu) | 説明変数の差に対するハザード比、予測した生存曲線と順位の一致度を求める |
| [相対重みと反復回数](weights.yu) | 三通りの分母を比較し、表の度数から共分散を求める |
| [平均ベクトルと共分散](covariance.yu) | 同時信頼区間と説明変数が多い場合の縮小推定を使う |
| [多変量分布](vectors.yu) | 1 成分を観測した後の条件付き分布と成分の差の分布を求める |
| [判別分析](discriminant.yu) | 平均の等しい 2 クラスの分散と事前確率から予測の違いを見る |
| [検出力と標本数](power.yu) | 2 群の割付を 1 対 1 から 1 対 2 に変え、80% の検出力を得る件数を比べる |
| [3 分割交差検証](cross_validation.yu) | 群名をダミー変数に変換し、各観測を一度ずつ評価用に回す |
| [時系列の予測](time_series.yu) | 自己回帰による 4 期先までの予測を過去 4 期の繰り返しと比べ、残差の自己相関を調べる |
| [移動統計と季節予測](windows.yu) | 四半期の系列を分解し、Holt-Winters モデルを新しい観測で更新する |
| [待ち時間の分布](fitting.yu) | ガンマ分布とワイブル分布を比較し、指数分布の適合度を再推定で調べる |
| [着信件数と経路の推定](count_fitting.yu) | ポアソン分布と負の二項分布を比較し、成否の記録とカテゴリから確率を推定する |
| [連続分布との比較](gof.yu) | 指定した分布と標本の分位点や累積確率のずれを調べる |
| [正規性](normality.yu) | 正規性検定の統計量や裾の対数確率を調べる |
| [小標本](small_samples.yu) | 対応を保ったブートストラップ、正確検定、並べ替え検定を目的に応じて使い分ける |
| [自作の計測器](methods.yu) | 自作の型から値を取り出し、移動平均と回帰予測を求める |
| [分布の再利用](laws.yu) | 正規分布の右裾、ポアソン乱数の続き、自作分布のシミュレーションを扱う |
| [事前分布からの更新](bayes.yu) | 観測を順に加えて、母数の信用区間と新しい観測の予測区間を求める |
| [列ごとに違う欠測](pairs.yu) | 気温、風速、日照時間から相関を求め、各組の件数を確認する |
| [型付きの売上表](dataframe.yu) | 営業日を抽出して地区を結合し、地区ごとの集計と交互作用を含む回帰から翌週の売上を予測する |
| [注文ごとの請求額](derived_columns.yu) | 特価の 0 円と未設定を区別し、数量と在庫を比べて請求額を計算する |
| [前後の値から欠損を補う](isolated_gaps.yu) | 等間隔の記録で、両隣に実測値がある欠損だけを補間する |
| [計器ごとの前日差](meter_readings.yu) | 計器別に累積値の差を取り、記録のない日をまたぐ差を除く |
| [状態が変わるまでの時間](state_changes.yu) | 同じ状態の繰り返しを除き、機械ごとに次の変更時刻までの分数を求める |
| [運転区間ごとの生産数](state_runs.yu) | 機械ごとに連続した運転と停止を区切り、生産数 0 と全件欠損を区別する |
| [雨が続いた日数](rainy_days.yu) | 雨が降らなかった日と欠測日で区切り、雨が続いた日数と区間内の降水量の合計・平均を求める |
| [訪問ごとの利用額](sessions.yu) | 利用者ごとに 30 分を超える空白で区切り、訪問ごとの最終時刻・操作数・合計額を出す |
| [受付の待ち人数](queue_lengths.yu) | 待ち人数を 0 未満にしない更新式を渡し、受付ごとに現在の人数と過去最大の人数を求める |
| [作業台のラベル](label_expiry.yu) | 同じ作業台の次の 2 件までラベルを引き継ぎ、交代時に打ち切る |
| [次の出発までの待ち時間](next_departure.yu) | 同じ停留所での次の出発までの時間と行数を求める |
| [不等間隔の測定値](irregular_readings.yu) | 同じ測定場所で行番号による補間と時刻による補間を比べる |
| [短い区間だけを補う](short_gaps.yu) | 両端に観測があり、欠損が 2 行までの区間だけを補間する |
| [店舗別の評価](preparation.yu) | 店舗表を結合し、訓練店舗の価格の中央値で欠損を補って別の店舗を予測する |
| [群の計算と前処理](features.yu) | 群内の順位を元の行へ戻し、頑健な尺度変換と主成分分析を組み合わせる |
| [群ごとに傾きを変える](design.yu) | 対比と交互作用を学習時と同じ順に並べて予測区間を出す |
| [率と件数の予測](glm.yu) | 二項応答をまとめて推定し、ポアソン回帰で曝露量が異なる対象を比べる |
| [二元配置と反復測定](anova.yu) | 不均衡な配置で平方和を比較し、条件間の差に対する検定を補正する |
| [混合効果モデル](mixed.yu) | 既知のグループと初めて観測するグループの予測区間を比べる |
| [欠測を含む時系列](kalman.yu) | 一時点先の予測と全観測による平滑化、将来の予測区間を比較する |
| [ARIMA](arima.yu) | 条件付き平方和で推定し、同じ開始位置の候補を AICc で比較する |
| [MCMC](mcmc.yu) | 2 本の HMC 連鎖、等裾区間、R-hat と有効標本数 |
| [ベイズ線形回帰](bayes_lm.yu) | 事後分布の更新、信用区間、同時に引いた予測標本 |
| [交差適合と処置効果](causal.yu) | 傾向スコア、重み付けの診断、二重ロバスト推定 |
| [操作変数による回帰](iv.yu) | 部分 R²、頑健な標準誤差、過剰識別と外生性の検定 |
| [分布の描画に使う値](plot_data.yu) | 階級、密度、経験分布、ひげと外れ値、参照線 |
| [曲線回帰](splines.yu) | 学習した節点を再利用して平均応答と傾きの区間を計算する |
| [原点を通る校正直線](origin.yu) | 相対精度を指定して校正し、平均応答と新しい観測の区間を比べる |
| [時系列の定常性](stationarity.yu) | ラグを選択して ADF 検定と KPSS 検定を比較する |
| [残差と構造変化](model_tests.yu) | 不均一分散、自己相関、Granger 検定と分割点の検定 |
| [不均衡パネル](panel.yu) | 観測のない組み合わせを予測し、二方向のクラスタ共分散を求める |
| [尤度と数値微分](optimize.yu) | プロビットの切片を求根と最適化で推定し、観測情報量とデルタ法で確率の標準誤差を求める。 |
| [繰り返し測定の個人差](random_coefficients.yu) | 切片と傾きの分散・共分散を推定し、既知の群と新しい群の予測区間を比べる。 |
| [順序のある回答と選択肢の確率](categorical.yu) | 回答を人数で集計した表に多項ロジットと順序回帰を当てはめ、確率と平均限界効果を比べる。 |
| [表から回帰と予測まで](model_data.yu) | カテゴリの水準、交互作用と行番号を保ち、列順が違う表に予測を返す。 |
| [件数と成功確率の予測](responses.yu) | 同じ表で観測時間と試行数を使い分け、予測を元の行に戻す。 |
| [外れ値と条件付き分位点](robust_regression.yu) | Huber 回帰、Tukey の重みを使う回帰、中央値と 2 割点の回帰を比較する。 |
| [非線形最小二乗法](nonlinear.yu) | 飽和曲線を数値微分と解析的な勾配の両方で推定し、平均の区間と個別の予測区間を求める。 |
| [数値積分と期待値](integration.yu) | 不等間隔の観測、無限区間、条件付き期待値 |
| [群平均の多重比較](comparisons.yu) | Tukey、Games–Howell、計画対比、Scheffé の区間を比べる |
| [回帰の診断と選択](regression.yu) | Cook 距離を調べ、Ridge の罰則係数を分割評価で選ぶ |
| [予測モデルの比較](prediction.yu) | 標準化とリッジ回帰を分割ごとに学習し、予測区間と列の重要度を調べる |
| [分類としきい値](classification.yu) | ガウス・ナイーブベイズと k 近傍法を使い、二値の ROC 曲線から面積を計算する |
| [群間比較と区間推定](effects.yu) | 群の全組合せを検定して多重性を調整し、効果量と同等性、比率の差と比を調べる |
| [アヤメの品種](iris.yu) | [R の iris を書き出す](classification.md)と、分類器 3 種を同じ評価行で比較できる |
| [学習と予測](fit.yu) | [16 行の訓練表](../fit-train.csv)と[別の評価表](../fit-test.csv)を読み、重回帰とロジスティック回帰を評価する。RMSE は 1、正解率は 0.75 |
| [大気の観測](airquality.yu) | 5〜8 月のデータから 9 月のオゾン濃度を予測する。以下の手順で R から CSV を書き出す |

### 実データを使う

[R に付属する airquality](https://stat.ethz.ch/R-manual/R-devel/library/datasets/html/airquality.html) は
日ごとの観測表で、オゾン濃度と日射量に欠損がある。元の 153 行のうち、両方を観測できた 111 行を使う。
下のコマンドは一時ディレクトリに CSV を作り、実行後にそのファイルを片付ける。

```sh
(
  set -eu
  tmp=$(mktemp -d)
  trap 'rm -f "$tmp/airquality.csv" && rmdir "$tmp"' EXIT
  (cd "$tmp" && Rscript --vanilla -e 'write.csv(datasets::airquality,"airquality.csv",row.names=FALSE)')
  target/release/yulang run examples/stats/airquality.yu -- "$tmp/airquality.csv"
)
```

訓練 82 行、評価 29 行。日射量、風速、気温から当てはめた線形回帰の RMSE は約 18.24、
MAE は約 15.11。最初の予測値は約 75.99、95% 予測区間は約 30.27 から 121.71 になる。
同じ列名を持つ CSV がある場合は最後の `yulang run` にそのパスを渡せばよい。

### 入力と返り値

- 基本の数値列は `list float`。数値リテラルの列はそのまま渡せる。
  型が既に `list int` の列は `xs.map: \x -> 1.0*x` で変換する。
  行列を取る関数は 1 行が 1 観測の `list (list float)` を使う。
- 列の長さを合わせて渡す。短い列の繰り返しや欠損の自動除外は行わない。
  データには有限値を使う。空の平均、定数列の相関、不正な確率、寸法の不一致などは
  `stats:` で始まるメッセージで実行を中断する。定義できない一部の報告項目には `nil` を使う。
- `float` は binary64。分布関数とその逆関数は数値近似である。極端なパラメータでの精度や
  すべての入力での収束を保証しない。確率、誤差率、信頼水準は 0 から 1 の尺度で渡す。

## 集計とデータの準備

### 概要と散らばり　`std::stats`

[Python の statistics](https://docs.python.org/3/library/statistics.html) や NumPy から移るときは、
特に分散の分母と分位点の定義に注意する。[実装](../../lib/std/stats.yu)と
[並べ替え・順位](../../lib/std/stats/order.yu)を参照。

| 目的 | Yulang | 定義・対応 |
| --- | --- | --- |
| 概要 | `describe xs` | `n, mean, sd, min, q1, median, q3, max`。標本標準偏差は 1 件なら `nil`、2 件以上なら `just` |
| 基本量 | `sum`, `mean`, `minimum`, `maximum`, `span`, `rms` | 補償和、平均、最小、最大、最大と最小の差、二乗平均平方根 |
| 散らばり | `variance`, `sd`, `sem` | 分母は n−1。R の var・sd に対応。sem は sd / √n |
| 母集団としての散らばり | `pvariance`, `psd` | 分母は n。NumPy の var・std の既定値に対応 |
| 標準化と形状 | `center`, `zscore`, `skewness`, `kurtosis` | 平均を引いた列、母標準偏差で割った列、補正なしの歪度と超過尖度 |
| 平均の種類 | `geometric_mean`, `harmonic_mean`, `trimmed_mean p xs` | 前二つは正の観測。最後は両端から各 ⌊pn⌋ 件を除く。0 ≤ p < 0.5 |
| 重み付き | `weighted_mean w xs`, `weighted_pvariance w xs` | 非負の重みを合計 1 に正規化。少なくとも一つは正 |
| 順序 | `order`, `sorted`, `rank` | 0 始まりの安定な添字順列、昇順の列、1 始まりの平均順位。同順位は元の位置に戻す |
| 分位点 | `median`, `quantile p xs`, `quantiles ps xs`, `iqr` | [R の type 7](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/quantile.html)。0 始まりの位置 (n−1)p を線形補間。複数の確率は一度のソートで求める |
| 絶対偏差 | `mad` | 中央値からの絶対偏差の中央値。R では `mad(x, constant=1)` |
| 度数 | `frequencies`, `modes`, `histogram edges xs` | 値と件数、すべての最頻値を昇順で返す。ヒストグラムは左閉右開、最終区間だけ右端も含む。範囲外は数えない |
| 経験分布 | `ecdf xs` | 値 x を受けて x 以下の割合を返す関数 |
| 2 列の関連 | `covariance x y`, `pcovariance x y`, `pearson x y`, `spearman x y` | 共分散の分母は順に n−1 と n。相関はピアソンと平均順位によるスピアマン |

### 表と欠損　`std::stats::table`

[delimited separator text](../../lib/std/stats/table.yu) は見出し付きの表をメモリに読み込む。
CSV なら `","`、TSV なら `"\t"` を指定する。先頭の UTF-8 BOM と空行を除き、引用しない欄は前後の
空白を落とす。二重引用符で囲んだ欄では空白・区切り・改行を保持し、連続する二つの引用符を一つに戻す。
引用する場合は区切りを ASCII 1 文字にし、引用符の外側に空白を置かない。空の列名、重複する列名、
列数の不一致、閉じていない引用符はエラーになる。`column_at index table` は 0 始まりの列番号で文字列の列を返す。
見出しで指定する場合は `column name table` を使う。

```yulang
use std::stats::*
use std::stats::table::*

my t = delimited "," "x,y\n0,4\nNA,8\n1,\n2.5,1.2e2"
my a = numeric_column_at 0 t
my b = numeric_column_at 1 t
my paired = complete_pairs a.present b.present a.values b.values
say (paired.x, paired.y)  // ([0.0, 2.5], [4.0, 120.0])
```

`numeric_column_at` と `numeric_column` は空欄と `NA` を欠損とし、`present` の該当箇所を false にする。
`values` の同じ位置に置いた 0 は仮の値なので、計算前に除外または補完する。
欠損を拒否して値の列だけを得るには `required_column_at index table` か `required_column name table` を使う。
数値欄は符号、小数点、e または E の指数に対応し、欄の長さと指数の絶対値の上限は各 1024。
[識別子や件数の列](responses.md)は `integer_column_at`、`count_column_at` で整数のまま読める。

- `complete_cases [mask1,mask2,...]` は全列に値がある行のマスクを作る。
- `std::stats` の `select mask xs` は true の行を保ち、`fill_missing value mask xs` は false の行を埋める。
  `complete_pairs left right xs ys` は両方に値がある行を入力順に残す。
  片方だけに値がある行をその列の集計に使う場合は、[行列の欠損位置](../bioc/missing.md)を保持して
  `col_observed_means` などを使う。[補完と予測の例](../bioc/observed_pca.yu)も参照。
- `gather ids xs` は 0 始まりの添字列に沿って抽出し、同じ添字の繰り返しも保つ。
  `select` と `gather` は数値、文字列、行列の行などに同じマスクや添字を適用できる。

### 群と分割入力　`std::stats::group`

[群の関数](../../lib/std/stats/group.yu)は文字列キーの初出順を使う。`factor keys` は
`levels` と 0 始まりの `codes`、`counts keys` は水準ごとの件数、
`crosstab rows columns` は水準名と度数行列 `cells` を返す。
`split_by keys xs` は群ごとの列を作り、`summarize_by f keys xs` は各群に
平均や中央値など数値を一つ返す関数を適用する。`moments_by keys xs` では
`counts, means, pvariances` をまとめて求める。

カテゴリ変数を説明変数にするときは、学習した `levels` の順を予測時にも使う。
`one_hot levels keys` は全水準に対応する指示変数の行列、`treatment levels keys` は
先頭の水準を基準としてその列を除いた行列を返す。切片を加える `lm` には後者を使う。
未登録の水準や重複した水準名はエラーになる。

```yulang
use std::stats::group::*

my first = [1,2,3].fold empty_moments observe
my result = [4,5,6].fold first observe
say: finish_moments result
```

`moments xs` は先頭から `observe` で集計した状態。
別々に集計した二つの状態は `merge_moments a b` で結合できる。
結合すると演算順が変わるため、逐次更新との間に丸めの差が生じうる。

### 外れ値・分布の比較　`std::stats::robust`

| [関数](../../lib/std/stats/robust.yu) | 使い方 |
| --- | --- |
| `winsorize lo hi xs`, `robust_scale xs`, `tukey_outliers k xs` | 二つの分位点で値を制限、中央値からの差を IQR で割る、四分位点から k×IQR を超えた行を真偽値で返す |
| `weighted_quantile p w xs` | 重み付き経験分布の逆関数。重み 0 は除外し、観測値間を補間しない |
| `theil_sen x y`, `kendall x y` | 傾きの中央値と残差の中央値による切片、同順位を補正した τ-b。全組を比較するため大きな列では注意 |
| `kde bandwidth xs` | 各正規カーネルの標準偏差をデータと同じ単位で指定し、密度を返す関数を作る |
| `gini xs`, `entropy w`, `kl_divergence w v` | 非負値のジニ係数、自然対数のエントロピーと KL ダイバージェンス。質量は内部で正規化する |

### 時系列　`std::stats::series`

[時系列の関数](../../lib/std/stats/series.yu)は入力順を保つ。`diff k xs` は k 期前との差、
`pct_change k xs` は k 期前で割った比から 1 を引いた値。`cumsum`、`cumprod`、`cummin`、
`cummax` は各位置までの集計を返す。`rolling k f xs` は長さ k の窓に f を適用する。
`rolling_sum`、`rolling_mean`、`rolling_sd`、`rolling_median` も窓幅を先に取る。
完全な窓だけを返すため、k が列長を超えると空になる。
元の表と行数をそろえて差を求める場合は、[型付きの列の `row_diff`](dataframe.md#前後の行を比べる) を使う。
`ewma alpha xs` は先頭値で始める指数平滑、`acf max_lag xs` はラグ 0 から指定位置までの
自己相関で、分母はすべて全標本の偏差平方和。`pacf max_lag xs` は同じ自己相関から
Levinson–Durbin 法で偏自己相関を計算し、ラグ 0 の 1 を先頭に置く。
`ccf max_lag x y` は −max_lag から max_lag の順で相互相関を返す。
[R の ccf](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/acf.html) と同様、
ラグ k では x[t+k] と y[t] を比べる。`durbin_watson errors` は残差の隣り合う差の
二乗和を残差平方和で割る。`lag_matrix k xs` の各行は 1 期前から k 期前までの値を並べる。

### 時系列の予測　`std::stats::forecast`

[自己回帰](../../lib/std/stats/forecast.yu)は入力を等間隔の観測として扱う。
`ar_fit k xs` は最初の k 行を説明変数のために使い、切片とラグ 1 から k までの係数を
最小二乗法で求める。`forecast_ar horizon fit` は直近の k 観測から始め、
次の時点の予測値を履歴に加えながら horizon 期先まで予測する。
`seasonal_naive period horizon xs` は最後の 1 周期を繰り返す比較用の予測である。

[Box 検定](https://www.stat.ethz.ch/R-manual/R-devel/library/stats/help/Box.test.html)には
`ljung_box lag fitted_lags xs` と `box_pierce lag fitted_lags xs` がある。
元の系列を調べるときの fitted_lags は 0、AR(k) の残差を調べるときは k を渡す。
参照する χ² 分布の自由度は lag − fitted_lags で、正である必要がある。

## 確率分布　`std::stats::dist`

[R の分布関数](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Distributions.html)の
名前を使い、分布を決める引数を先に置く。評価点を最後に置くので、同じ分布を何度も使える。

```yulang
use std::stats::dist::*

my upper = snorm 0 1
say: [0,1,2,8,10].map upper
say: qt 12 0.975
say: sbinom 20 0.5 14   // 20 回のうち 15 回以上成功する確率
```

[連続分布](../../lib/std/stats/dist.yu)と[離散分布](../../lib/std/stats/counts.yu)の関数は
[scipy.stats](https://docs.scipy.org/doc/scipy/reference/stats.html) の
`pdf` / `pmf`、`cdf`、`sf`、`ppf` の順に対応する。
`p` は P(X ≤ x)、`s` は P(X > x)。小さい上側確率には直接 `s` を使う。
正規分布の対数確率は `log_pnorm mu sigma x` と `log_snorm mu sigma x` を使う。
例えば `log_snorm 0 1 50` は約 −1254.831。確率に変換すると 0 に丸まる領域も扱える。
`q` の最後の引数は 0 と 1 の間の確率で、`qunif` のみ両端も受け付ける。
離散分布の評価点は整数。離散分位点は下側確率が指定値以上になる最小の整数を求め、
跳びの位置では丸め誤差を考慮する。

| 分布 | 先に渡す引数 | 密度・質量 | 下側 | 上側 | 分位点 |
| --- | --- | --- | --- | --- | --- |
| 正規 | 平均、標準偏差 | `dnorm` | `pnorm` | `snorm` | `qnorm` |
| t | 自由度 | `dt` | `pt` | `st` | `qt` |
| χ² | 自由度 | `dchisq` | `pchisq` | `schisq` | `qchisq` |
| F | 分子自由度、分母自由度 | `df` | `pf` | `sf` | `qf` |
| ガンマ | 形状、率 | `dgamma` | `pgamma` | `sgamma` | `qgamma` |
| ベータ | 形状 a、形状 b | `dbeta` | `pbeta` | `sbeta` | `qbeta` |
| 一様 | 下端、上端 | `dunif` | `punif` | `sunif` | `qunif` |
| 指数 | 率 | `dexp` | `pexp` | `sexp` | `qexp` |
| 対数正規 | 自然対数の平均、自然対数の標準偏差 | `dlnorm` | `plnorm` | `slnorm` | `qlnorm` |
| ロジスティック | 位置、尺度 | `dlogis` | `plogis` | `slogis` | `qlogis` |
| コーシー | 位置、尺度 | `dcauchy` | `pcauchy` | `scauchy` | `qcauchy` |
| ワイブル | 形状、尺度 | `dweibull` | `pweibull` | `sweibull` | `qweibull` |
| ラプラス | 位置、尺度 | `dlaplace` | `plaplace` | `slaplace` | `qlaplace` |
| ガンベル（最大値） | 位置、尺度 | `dgumbel` | `pgumbel` | `sgumbel` | `qgumbel` |
| レイリー | 尺度 | `drayleigh` | `prayleigh` | `srayleigh` | `qrayleigh` |
| パレート I 型 | 形状、尺度（下端） | `dpareto` | `ppareto` | `spareto` | `qpareto` |
| 対数ロジスティック | 形状、尺度（中央値） | `dllogis` | `pllogis` | `sllogis` | `qllogis` |
| 逆ガンマ | 形状、尺度 | `dinvgamma` | `pinvgamma` | `sinvgamma` | `qinvgamma` |
| 三角 | 下端、最頻値、上端 | `dtriang` | `ptriang` | `striang` | `qtriang` |
| 二項 | 試行数、成功確率 | `dbinom` | `pbinom` | `sbinom` | `qbinom` |
| ポアソン | 平均 | `dpois` | `ppois` | `spois` | `qpois` |
| 負の二項 | size、成功確率 | `dnbinom` | `pnbinom` | `snbinom` | `qnbinom` |
| 幾何 | 成功確率 | `dgeom` | `pgeom` | `sgeom` | `qgeom` |
| 超幾何 | 母集団の成功数、失敗数、非復元抽出数 | `dhyper` | `phyper` | `shyper` | `qhyper` |
| カテゴリ | 非負の重みの列 | `dcat` | `pcat` | `scat` | `qcat` |
| ベータ二項 | 試行数、形状 a、形状 b | `dbetabinom` | `pbetabinom` | `sbetabinom` | `qbetabinom` |

率は尺度の逆数。幾何分布は最初の成功までの失敗回数で、0 から数える。
負の二項分布は size が正の整数なら、その回数成功するまでの失敗回数を表す。
逆ガンマは率 1 のガンマ変数 G に対する尺度 / G。三角分布の最頻値はどちらの端にも置ける。
カテゴリは 0 から始まり、重みの和を 1 に揃える。ベータ二項の試行数 n は非負の整数。
超幾何・カテゴリ・ベータ二項の累積確率と分位点の計算には、台の大きさに比例する作業領域を使う。

## 正の引数の特殊関数　`std::stats::special`

`log_gamma a` と `log_beta a b` はガンマ関数とベータ関数の自然対数。
`digamma a` と `trigamma a` は `log_gamma` の 1 階微分と 2 階微分に対応する。
引数はいずれも有限の正の値。例えば次の式で `digamma` の漸化式を確認できる。

```yulang
use std::stats::special::*

say: log_gamma 6
say: log_beta 2 3
say: digamma 2 - digamma 1
say: trigamma 1
```

## 分布を値として使う　`std::stats::laws`

引数を先に与えておくと、同じ分布の密度 `pdf` または確率質量 `pmf`、下側確率 `cdf`、
上側確率 `sf`、分位点 `ppf` をドットで呼べる。`between lo hi` は `lo < X ≤ hi` の確率。
`draw seed n` は `n` 個の一様乱数を分位点に変換し、`{values,seed}` を返す。
離散分布の分位点と標本は整数。パラメータの検査は通常、対応する関数を評価するときに行う。
`categorical` と `beta_binomial` は構築時に両側の累積確率表を用意し、分位点は二分探索で求める。

```yulang
use std::stats::laws::*

my z = normal 0 1
my events = poisson 3
say (z.sf 1.96, z.ppf 0.975, z.between 8.0 8.2)
say (events.pmf 3, events.sf 5, events.ppf 0.95)
my batch = events.draw 42 5
say (batch.values, (events.draw batch.seed 2).values)
```

| 種別 | コンストラクタと引数 |
| --- | --- |
| 連続 | `normal mu sigma`、`student_t df`、`chi_squared df`、`f_dist df1 df2` |
| 連続 | `gamma_dist shape rate`、`beta_dist a b`、`uniform a b`、`exponential_dist rate` |
| 連続 | `lognormal mu sigma`、`logistic_dist mu scale`、`cauchy mu scale`、`weibull shape scale` |
| 連続 | `laplace mu scale`、`gumbel mu scale`、`rayleigh scale`、`pareto shape scale` |
| 連続 | `loglogistic shape scale`、`inverse_gamma shape scale`、`triangular lo mode hi` |
| 離散 | `bernoulli p`、`categorical weights`、`beta_binomial n a b` |
| 離散 | `binomial n p`、`poisson rate`、`negative_binomial size p`、`geometric p`、`hypergeometric m n k` |

手元の 4 関数を `continuous d p s q` または `discrete d p s q` に渡すと
`continuous_law` または `discrete_law` になる。自分の型に
`ContinuousLaw`（`pdf`、`cdf`、`sf`、`ppf`）を実装すると `draw_continuous seed n law` と
`interval_probability law lo hi` を共有できる。`CountLaw`（`pmf`、`at_most`、`above`、
`count_quantile`）には `draw_counts` と `count_probability` がある。
`at_most k` は `P(X ≤ k)`、`above k` は `P(X > k)`。

`d.interval level` は左右の裾に同じ確率を割り当てた中央区間。`central_interval level d` と
`central_count_interval level d` を自作の連続・離散分布にも使える。離散分布では
両端を含む区間の確率が指定値を上回ることがある。

`location_scale mu scale d` は連続変数 X を mu + scale × X に変換する。
`truncated lo hi d` は有限な区間内に条件付ける。区間の確率が正の数として表現できることが必要。
どちらも `continuous_law` を受け取る。自作の `ContinuousLaw` は
`continuous d.pdf d.cdf d.sf d.ppf` で関数を束ねてから渡す。

```yulang
use std::stats::laws::*

my t = (student_t 5).location_scale 2 4
my tail = (normal 0 1).truncated 8 9
my counts = beta_binomial 10 2 3
say (t.interval 0.95, tail.ppf 0.5)
say (counts.interval 0.9, counts.sf 7)
say: (categorical [1,0,3,4]).draw 42 8
```

## 検定と推定　`std::stats::infer`

[検定](../../lib/std/stats/infer.yu)の `p_value` は、符号のある対立仮説では両側。
F による分散分析や χ² 検定では統計量の上側確率を返す。
独立な 2 群の平均を等分散の仮定なしで比べるには `welch_t` を使う。
[R の t.test](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/t.test.html)
のように同じ観測単位の前後を比べる場合は `paired_t` を選ぶ。

```yulang
use std::stats::infer::*

my a = [7,8,8,9,11]
my b = [3,4,5,6,7,12]
my fit = welch_t a b
say (fit.estimate,fit.stderr,fit.df,fit.statistic,fit.p_value)
say: t_interval 0.95 fit
say: fisher_exact 1 9 11 3
```

| 目的 | 関数と引数 | 計算内容 |
| --- | --- | --- |
| 1 標本 | `t_test mu xs` | 母平均が mu かを検定。推定値は標本平均 |
| 2 標本 | `paired_t x y`、`welch_t x y`、`pooled_t x y` | 対応あり、独立・不等分散を許す、独立・等分散を仮定。差は x − y の向き |
| 推定区間と効果量 | `t_interval level result`、`cohens_d x y` | 上記 4 種の t 検定で平均または平均差の `lower, upper` を返す。d はプールした標準偏差で割った平均差 |
| 相関 | `pearson_test x y`、`pearson_interval level x y` | 相関係数 0 の検定、Fisher の z 変換を使う近似区間。区間には 4 対以上が必要 |
| 順位相関 | `spearman_test x y` | 平均順位の相関に基づく大標本の t 近似。小標本では下の `permutation_association` も参照 |
| 分散比 | `variance_test x y` | 正規性を仮定して 2 群の分散比を F 分布で検定 |
| 独立な複数群 | `anova groups`、`welch_anova groups`、`kruskal_wallis groups` | 1 群ずつの観測列を並べて渡す。等分散の一元配置分散分析、不等分散を許す Welch 法、同順位を補正した順位検定 |
| 対応のある複数条件 | `friedman blocks` | 1 行が 1 組、各列が条件。各行で順位を求め、同順位を補正する。2 組以上、3 条件以上が必要 |
| 等分散性 | `levene groups`、`bartlett groups` | 群中央値からの絶対偏差を使う Brown–Forsythe 型、正規性を仮定する Bartlett 検定 |
| 分布の形 | `jarque_bera xs` | 歪度と超過尖度を使う漸近 χ² 検定 |
| 順位 | `mann_whitney x y`、`signed_rank x y` | 独立 2 群の x 側の U、対応のある差の正負の順位和の小さい方。後者は差 0 を除外。ともに同順位を補正し、連続性補正なしの正規近似を使う |
| 符号・不一致 | `sign_test x y`、`mcnemar b c` | 差 0 を除く符号検定。McNemar は不一致の 2 セルから正確な両側 p 値だけを返す |
| 1 群の比率 | `binomial_test p k n`、`wilson_interval level k n`、`binomial_interval level k n` | n 試行 k 成功。正確二項検定、Wilson 区間、Clopper–Pearson 区間 |
| 2 群の比率 | `proportion_test k1 n1 k2 n2` | 帰無仮説のもとでの共通比率を使う z 検定。連続性補正なし |
| 2 × 2 表 | `fisher_exact a b c d` | 行順に整数の度数を渡す。観測表以下の確率の表を合計し、片側の `less, greater` も返す |
| 度数 | `goodness_of_fit observed expected`、`chi_square table` | 合計の等しい度数列の適合度、分割表の独立性。いずれも Pearson の χ²、連続性補正なし。期待度数は正 |

### 小標本の順位検定　`std::stats::exact`

[正確検定](../../lib/std/stats/exact.yu)は帰無仮説の下での配置数を整数で数え、
最後に確率へ変換する。すべて両側の `p_value` と `statistic` を返す。

- `signed_rank_exact x y` は対応のある差から 0 を取り除く。絶対値の同順位には平均順位を使い、
  正負の符号が等確率で独立としたときの順位和の分布を求める。差がすべて 0 なら p 値は 1。
- `mann_whitney_exact x y` は第 1 群の U を返す。`ks_two_sample x y` は 2 群の経験分布の
  最大絶対差を使う Kolmogorov–Smirnov 検定。両者とも独立 2 標本を扱い、
  2 群を合わせた列に同じ値が複数ある場合は中断する。

標本サイズを m、n とすると、2 標本 KS 検定で数える格子点は (m+1)(n+1) 個。
順位和の検定では小さい側の順位和に応じて作業領域が増える。大標本で近似を使う場合は
`std::stats::infer` の `mann_whitney`、`signed_rank` も参照。

### 多重検定　`std::stats::adjust`

[調整済み p 値](../../lib/std/stats/adjust.yu)は入力の順序で返す。
[R の p.adjust](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/p.adjust.html) の
`bonferroni`、`holm`、`hochberg` は同名で、`BH` と `BY` はそれぞれ
`benjamini_hochberg` と `benjamini_yekutieli` に対応する。

## 回帰と評価

### モデル　`std::stats::model`

[回帰](../../lib/std/stats/model.yu)では各行に説明変数だけを並べる。切片を自動で加える。
`coefficients` と `stderr` の先頭は切片で、続く要素は元の列の順。説明変数の順序は予測時も同じにする。

```yulang
use std::stats::model::*
use std::stats::metrics::*

my x = [[0,1],[1,1],[2,0],[3,0],[4,1]]
my y = [1,4,7,9,12]
my fit = lm x y
say (fit.coefficients,fit.stderr,fit.sigma)
say: predict fit [[5,0],[5,1]]
say: rmse y fit.fitted
```

- `linear_fit xs ys` は単回帰の `intercept, slope` を返す。
- `lm rows y` と `weighted_lm weights rows y` は QR 分解で最小二乗問題を解く。
  重みはすべて正とし、残差平方に掛ける。残差自由度 `df`、残差標準誤差 `sigma`、
  当てはめ値 `fitted`、残差 `residuals` も返す。観測数は切片を含む係数の個数より多くする。
- `logistic limit rows labels` は 0 と 1 の列、`poisson_fit limit rows counts` は
  非負の整数列を受け取る。後者には 1 件以上の正の値が必要。どちらも罰則なしの反復再重み付け
  最小二乗法で `fitted, deviance, iterations, converged` を返す。反復上限に達して
  `converged` が false なら推定途中の値である。完全分離の診断は行わない。
- `predict fit rows` は線形予測子を返す。ロジスティック回帰で確率を求めるには
  `predict_probability fit rows`、ポアソン回帰で期待件数を求めるには `predict_count fit rows` を使う。

### 係数の検定と予測区間　`std::stats::report`

[推定結果の要約と区間](../../lib/std/stats/report.yu)に使う信頼水準は、例えば 95% なら 0.95。
区間は個々の係数または予測先ごとに計算する。線形モデルの通常の t 分布と F 分布による
推論では、誤差が独立で正規分布に従い、分散が等しいことを仮定する。
重み付きモデルでは、誤差分散が重みに反比例すると仮定する。

| 関数 | 内容 |
| --- | --- |
| `lm_summary fit` | 説明変数を 1 列以上持つ線形回帰の決定係数、自由度調整済み決定係数、残差標準誤差、モデル全体の F 検定 |
| `lm_table level fit` | 線形回帰の係数、標準誤差、t 統計量、両側 p 値、区間の両端を列ごとに返す |
| `vcov fit` | 線形回帰係数の分散共分散行列 |
| `glm_table level fit` | 収束したロジスティック回帰・ポアソン回帰の係数に対する Wald 検定と正規近似区間 |
| `mean_interval level fit rows` | 線形回帰での平均応答の信頼区間 |
| `prediction_interval level fit rows` | 新たな 1 観測の予測区間。重み付き回帰では将来の観測の重みを 1 とする |

[R の predict.lm](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/predict.lm.html)
の `confidence` と `prediction` に相当する最後の 2 関数はどちらも
`estimate, stderr, lower, upper` を返す。後者の `stderr` は新たな観測の誤差も含む。

```yulang
use std::stats::model::*
use std::stats::report::*

my fit = lm [[1],[2],[3],[4]] [2,4,5,9]
say: lm_summary fit
say: lm_table 0.95 fit
say: mean_interval 0.95 fit [[5]]
say: prediction_interval 0.95 fit [[5]]
```

### 予測誤差と分類指標　`std::stats::metrics`

[各指標](../../lib/std/stats/metrics.yu)では実測値を先に、予測値を最後に渡す。
学習に使わなかった行で指標を計算する例を [fit.yu](fit.yu) に置いた。

| 入力 | 関数 | 返り値 |
| --- | --- | --- |
| `y fitted` | `residuals`、`mse`、`rmse`、`mae`、`median_absolute_error` | 実測値と予測値の差、平均二乗誤差、その平方根、絶対誤差の平均・中央値 |
| `y fitted` | `r_squared`、`mape` | 決定係数。平均絶対パーセント誤差は割合で返す。実測値に 0 があれば MAPE は中断する |
| `threshold y scores` | `confusion`、`binary_report` | 閾値以上が陽性。件数 `tn, fp, fn, tp` に加え、後者は `accuracy` と、分母 0 なら `nil` になる `precision, recall, specificity, f1` を返す |
| `y probabilities` | `log_loss`、`brier_score` | 自然対数の平均損失と確率の平均二乗誤差。実際のクラスに確率 0 を与えたときの対数損失は無限大 |
| `y scores` | `roc_auc`、`average_precision` | 平均順位による ROC 曲線下面積。平均適合率は等しいスコアをまとめ、再現率の増分で適合率を重み付けする |

### 多変量解析　`std::stats::multivariate`

[行列の関数](../../lib/std/stats/multivariate.yu)は行の長さを揃えて使う。
`transpose` で行と列を入れ替え、`column_means`、`covariance_matrix`、
`correlation_matrix` で各列の平均、標本共分散行列、相関行列を計算する。

- `standardizer rows` が学習した `means, scales` を `standardize fit rows` に渡す。
  各列の平均と母標準偏差を使う。定数列は事前に除く。
- `pca rows` は各列を中心化して片側 Jacobi 法で特異値分解する。観測数は 2 以上で列数以上。
  `components` の各行が主軸で、標本分散 `variance` の降順。`explained_ratio` は寄与率。
  `project_pca fit rows` で、新しい行を学習時の平均で中心化して主成分得点を求める。
  主軸の符号や等しい特異値に対応する基底には任意性がある。
- `kmeans limit initial rows` は初期中心を明示する。`centers, labels, inertia, iterations, converged`
  を返す。ラベルは 0 始まりで、空のクラスタが生じると中断する。`cluster_labels centers rows` で
  各行を最も近い中心に割り当てる。

## 生存時間　`std::stats::survival`

[右打ち切りのある観測](../../lib/std/stats/survival.yu)では、イベント発生を true、
打ち切りを false とする。`kaplan_meier times events` は時刻ごとの
`times, risk, events, survival, nelson_aalen` を返す。最後の列は Nelson–Aalen 累積ハザード。
同時刻の打ち切り例はその時刻のリスク集合に含める。

`survival_at curve t` は時刻 t のイベントを反映した生存率、
`median_survival curve` は生存率が初めて 0.5 以下になる時刻を返す。未到達なら `nil`。
`logrank t1 e1 t2 e2` は 2 群の生存曲線を比較する。
[scipy.stats.logrank](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.logrank.html)
と同様に、符号付き z 統計量と両側 p 値を返す。

## 乱数と再標本化　`std::stats::sample`

[シミュレーション](../../lib/std/stats/sample.yu)では整数の seed を 1 から 2147483646 までで指定する。
結果の `values` が出力列、`seed` が次の状態。Park–Miller 法を使い、正規乱数は
Marsaglia の極座標法で生成する。Python や R で同じ seed を使ったときの列とは異なる。

```yulang
use std::stats::*
use std::stats::sample::*

my a = rnorm 42 5
my b = rnorm a.seed 5
my boot = (a.values+b.values) | bootstrap b.seed 200 mean
say: percentile_interval 0.95 boot.values
```

| 関数 | 返り値 |
| --- | --- |
| `runif seed n`、`rnorm seed n` | 開区間 (0,1) の一様乱数、標準正規乱数 |
| `simulate seed n inverse` | 分位点関数に一様乱数を渡して生成する。例として `simulate 42 10 (qbinom 12 0.3)` は整数列を生成する |
| `sample_indices seed n size`、`fold_ids seed k n` | 0 から size−1 の非復元抽出、n 行をランダムに k 分割したときの 0 始まりの所属番号。各分割の行数の差は 1 以内 |
| `sample seed n xs`、`resample seed n xs`、`shuffle seed xs` | 非復元抽出、復元抽出、全要素の無作為な並べ替え |
| `bootstrap seed repetitions f xs`、`percentile_interval level estimates` | 元の標本と同数を復元抽出して f を計算した列、その両側パーセンタイル区間 |
| `bootstrap_pairs seed repetitions f x y`、`basic_interval level estimate estimates` | 対を保って復元抽出し 2 列の関数を評価する。基本ブートストラップ区間は分位点を元の推定値のまわりで反転する |
| `jackknife f xs` | 1 件ずつ除いたときの `values`、バイアス推定値 `bias`、標準誤差 `stderr` |

`sample_indices 42 4 1000000000` は 10 億件から 4 件を選び、`values` に
`[705893, 126542223, 579310010, 565444342]`、`seed` に `565444343` を返す。
少数の位置だけを選ぶときは入れ替えた位置を記録し、母集団の長さの配列を作らない。
全件を並べ替える場合と同じシードなら、その先頭から同じ順で選ばれる。
1 件以上選ぶ場合の `size` の上限は 2,147,483,646。0 件ならシードを消費しない。

### 並べ替え検定

[小標本の例](small_samples.yu)では、同じ 2 列でも問いに応じて取り出し方を変えている。

- `permutation_test seed repetitions f x y` は独立 2 群の観測値をまとめ、群の大きさを保って
  ランダムに割り当て直す。群を交換できるという帰無仮説の下で平均差などを調べる。
- `permutation_association seed repetitions f x y` は同じ長さの 2 列のうち片方だけを並べ替える。
  列が独立という帰無仮説の下で順位相関などを調べる。

両者とも 0 を中心にした統計量を選ぶ。`statistic` は元の統計量、`extreme` は
絶対値が観測値以上になった回数で、丸めによる微小差は同値として扱う。
返す `p_value` は (extreme+1)/(repetitions+1) によるモンテカルロ推定値である。

[参照値との照合方法と検証範囲](../../notes/verification/2026-12-22-statistics.md)も参照。
