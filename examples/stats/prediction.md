# 予測モデルを同じ手順で検証する

[分析の手順に戻る](README.md) ・ [交差検証から予測区間までの実行例](prediction.yu)

## 学習と予測　`std::stats::prediction`

`Predictor` は `predict_one` で数値の 1 行から予測値を 1 個返す。
`std::stats::methods` の `Prediction` と `ModelTraining` を開くと、モデルや行列から
次のように呼べる。

```yulang
use std::stats::prediction::*
use std::stats::methods::*
use std::stats::features::*
use std::stats::metrics::*
use std::stats::regularized::*
use std::stats::learners::*

my x = [[1,6],[2,5],[3,3],[4,4],[5,2],[6,6]]
my y = [3,6,5,9,8,13]
my folds = [0,1,2,0,1,2]
my train = fit_regressor z_scaler (linear_estimator (ridge 0.5))
my errors = x.evaluate_folds folds train mae y
say (errors.scores, errors.mean, errors.sd)
say: x.cross_fit folds (knn_regressor 2) y
my final = train x y
say: final.predict_one [2,5]
say: final.predict_rows [[2,5],[3,5]]
```

- `predictor f` は 1 行に対する関数を `regressor` に包む。`predict_rows model rows` は
  `Predictor` の実装を各行に適用し、有限の予測値を入力順に返す。
  `regressor` では `model.predict rows` と `model.score rows y`（決定係数）も使える。
- `linear_estimator lm`、`linear_estimator (ridge 0.5)`、`knn_estimator 2` は
  `train rows y` で `regressor` を返す学習関数。学習済みなら回帰の `fit.as_predictor`、
  近傍回帰の `fit.neighbor_predictor` で同じ型にそろえられる。反復法では `fit.converged` を確認してから変換する。
- `knn_regressor 2` の戻り値 `neighbor_regressor` も直接 `Predictor` として使える。
  `.neighbors` で近傍の添字を調べるときはこの型を保つ。次の例は `methods` だけで動く。

```yulang
use std::stats::methods::*

my x = [[1],[2],[3],[4]]
my near = x.knn_regressor 2 [1,2,5,7]
say: near.neighbors [[3]]
say: near.predict_one [3]
my cal = near.split_conformal 0.6 [[1],[3],[4]] [0,3,8]
say: cal.conformal_interval [[3.1]]
```

- ロジスティック回帰とポアソン回帰で `as_predictor` が返すのは線形予測子。
  確率と期待件数にはそれぞれ `fit.probability_predictor` と `fit.count_predictor` を使う。
  この二つは未収束の推定を拒否する。
- `fit_regressor preprocess train rows y` はまず `preprocess rows` を学習し、
  変換後の行で `train` を呼ぶ。`compose_predictor step model` は既に学習した前処理と
  `regressor` または `neighbor_regressor` の行関数を合成する。自作型をこの 2 関数に渡すときは学習関数から
  `predictor f` を返す。変換は [前処理のガイド](features.md)を参照。
- `cross_fit ids train rows y` は各行について、同じ分割の行を除いて学習したモデルの予測を返す。
  `evaluate_folds ids train score rows y` は同じ `predictions` のほか、各分割での
  `scores` とその単純平均 `mean`・標本標準偏差 `sd` を返す。分割番号は 0 からの連番。
  分割単位の学習を呼び出し側で制御する場合は [cross_predict](preparation.md) も使える。

### 自作モデルの予測区間

学習に使わなかった校正用データを `split_conformal` に渡す。`conformal_radius level y fitted` は
絶対残差を昇順に並べ、1 から数えて `ceil((n+1)*level)` 番目の値を選ぶ。
線形補間は行わない。例えば 90% の有限な区間には校正用データが最低 9 件必要となる。
該当する順位がなければ停止する。

```yulang
use std::stats::methods::*
use std::stats::prediction::*

struct plane {a:float, b:float} with:
    impl Predictor:
        pub m.predict_one row = m.a*row[0]+m.b*row[1]

my m = plane {a:2,b:3}
my x = [[1,2],[3,4],[5,6],[7,8]]
my cal = m.split_conformal 0.8 x [8,19,26,36]
my bounds = cal.conformal_interval [[1,3],[1,1]]
say (cal.radius, bounds)
say: [12,8].interval_report 0.8 bounds.lower bounds.upper
say: m.partial_dependence 0 [2,5,10] x
```

`conformal_interval` は点予測 `estimate` に半径 `radius` を加減して `lower`、`upper` を返す。
校正用の行と将来の観測が交換可能で、予測規則を校正前に固定した場合の周辺被覆率を対象とする。
特徴量の値ごとに同じ被覆率になるとは限らない。時系列など分布の変わる観測に適用する場合は
この仮定を別途検討する。`interval_report` は両端を含む実測被覆率 `coverage`、平均幅
`mean_width`、平均 Winkler スコア `winkler` を返す。スコアは幅に区間外の距離の
`2/(1-level)` 倍を加えたもので、小さいほどよい。

### 予測への寄与を調べる

- `model.ice_curves j grid rows` は列 `j`（0 始まり）だけを `grid` の各値に置き換えた予測。
  行は観測、列は指定した値の順となる。`partial_dependence` は各列の平均を返す。
- `model.permutation_importance seed repeats loss rows y` は、各列だけを並べ替えたときの
  `loss y fitted` の増加量を求める。`mse`、`mae` など小さいほどよい損失を使う。
  `baseline` は元の損失、`importances` は列ごとに反復を並べた行列、`mean` と `sd` は
  各列の平均と母標準偏差。同じ反復では全列で共通の順列を使い、続きの `seed` を返す。
  学習時とは別の評価用データで調べる。強く相関する説明変数では、実際には現れない組合せを
  評価することがある。これらの指標だけでは因果効果は決まらない。
