# 曲線の当てはめと傾きの区間

## 学習した基底を再利用する　`std::stats::splines`

[曲線回帰の実行例](splines.yu)では、学習標本 `x` から作った `curve_basis` を
新しい点でも使う。予測時に分位点を選び直すと別の列になり、学習時の係数を使えない。

```yulang
use std::stats::methods::*

my x = [1,2,2,3,4,5,6,8,9,10]
my y = [2,4,3,5,7,8,4,6,7,9]
my basis = x.natural_spline_df 4
my fit = basis.curve_regression x y
say basis.breaks
say: fit.mean_interval 0.95 [1,4,8,12]
say: fit.slope_interval 0.95 [1,4,8,12]
```

| 関数 | 基底と範囲外の扱い |
| --- | --- |
| `orthogonal_poly degree xs` | 定数列を除いた `degree` 列。学習点での積の和が単位行列になるよう三項漸化式で正規化する。同じ係数で範囲外にも多項式を延ばす。 |
| `bspline_basis degree breaks` | 端の節点を重ねた B スプラインから先頭列を除く。列数は次数と内部節点数の和。区間外には端の多項式を延ばす。 |
| `natural_spline breaks` | 自然 3 次スプライン。両端の 2 階微分は 0 で、範囲外は直線。先頭の節点では全列が 0、それ以降の節点では単位行列になる。 |
| `bspline_df degree df xs`、`natural_spline_df df xs` | 切片を除く列数 `df` を指定し、最小値と最大値を両端に、内側には等間隔の確率に対応する標本分位点を使う。 |

`breaks` は両端を含めて狭義単調増加とする。節点が重なるときは列数を減らすか、
節点を明示する。`bspline_weights degree breaks xs` では先頭列も含む全列を返す。
各行の和が 1 になるので、切片を加える `lm` には `basis_rows basis xs` の方を渡す。

```yulang
use std::stats::splines::*
use std::stats::features::*

my b = bspline_basis 3 [1,3,6,10]
say: basis_rows b [1,2,3,8,11]
say: basis_derivatives 1 b [1,2,3,8,11]
say: reconstruct (basis_step b) [[2],[3],[11]]
```

`basis_derivatives order basis xs` は元の変数について `order` 回微分する。
0 は基底そのもの、次数を超えると 0。微分が不連続な内部節点では右側、
右端では左側の値を採る。`basis_step` は 1 列を入力とする `feature_map` に変換する。
設計行列を作り、[別の説明変数や交互作用を加える](design.md)こともできる。

## 当てはめと推定の対象

`curve_regression basis xs y` は切片のある最小二乗回帰を行う。
`curve_model` は学習した基底、QR 分解の上三角部分、係数、残差を保持し、
`Predictor`、`CoefficientModel`、`FittedValues` を実装する。`predict_one` には 1 列の行、
`predict_curve` とモデルの `predict` には点の列を渡す。`evaluate` と `slope` は 1 点を受け取る。
`std::stats::methods` を読み込むと `CurveRegression` の同名メソッドも使える。

```yulang
use std::stats::splines::*

my x = [0,1,2,3,4,5,6]
my fit = curve_regression (orthogonal_poly 2 x) x [0,2,5,10,15,22,33]
say: predict_curve fit [1.5,2.5]
say: curve_interval 0.95 fit [1.5,2.5]
say: curve_prediction_interval 0.95 fit [1.5,2.5]
say: slope_interval 0.95 fit [1.5,2.5]
```

`curve_interval` は平均応答、`curve_prediction_interval` は独立な新しい 1 観測、
`slope_interval` は平均応答の 1 階微分を対象とする。区間は独立で等分散の正規誤差を仮定し、
指定した基底を固定した点ごとの t 区間。節点や次数の選択の不確かさは含めない。
R の `splines::ns` とは座標が違うので、同じ節点で当てはめた予測値を比較する。
