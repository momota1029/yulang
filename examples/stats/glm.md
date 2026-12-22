# 一般化線形モデル

## まとめた応答と観測量　`std::stats::glm`

[実行例](glm.yu)は同じ数値行列で二項応答、ポアソン応答と負の二項応答を扱う。
いずれも 1 行が観測単位で切片は自動。`GeneralizedRegression` のメソッドは
行列の後に反復上限を取る。関数として呼ぶ場合は `binomial_glm limit rows hits trials`
のように引数を渡す。

```yulang
use std::stats::methods::*

my x = [[0],[1],[2],[3],[4],[5],[6],[7]]
my fit = x.binomial_probit 60 [0,1,0,1,2,4,2,6] [3,3,3,4,5,5,5,7]
say fit.summary
say: fit.glm_table 0.95
say: fit.mean_interval 0.95 [[2],[4]]
```

| 応答 | メソッド | リンク |
| --- | --- | --- |
| 0 と 1 の数値列 | `logit_fit`、`probit_fit`、`cloglog_fit` | ロジット、プロビット、補対数対数 |
| 成功数、試行数の整数列 | `binomial_glm`、`binomial_probit`、`binomial_cloglog` | 同上 |
| 非負整数の件数 | `poisson_glm`、`poisson_offset`、`poisson_exposure` | 対数 |
| 非負整数、既知のサイズ `k` | `negative_binomial_fit`、`negative_binomial_offset` | 対数、分散は μ + μ²/k |
| 正の連続量 | `gamma_glm`、`inverse_gaussian_glm` | 対数、分散は φμ²、φμ³ |

```yulang
use std::stats::methods::*

my x = [[0],[1],[2],[3],[4],[5]]
my events = [1,3,1,5,4,8]
my exposure = [1,2,1,2,1,2]
my m = x.poisson_exposure 60 exposure events
say: m.predict [[3]]
say: m.predict_exposure [1,2] [[3],[3]]
say: m.quasi_table 0.95
```

`poisson_offset limit offsets rows counts` は既知の値を線形予測子に加算する。
`poisson_exposure` は正の曝露量の対数を使う。`negative_binomial_offset` は上限の直後に
`k`、その後にオフセットを取る。`negative_binomial_fit` はオフセットを 0 とする。
`predict_link` は新しい行の線形予測子、`predict` はその逆リンクで、両方とも新しいオフセットは 0。
`predict_offset` と `predict_exposure` には予測先のオフセット、曝露量を明示する。
例えば 2 番目の例は単位時間の率、1 時間と 2 時間での期待件数の順に出力する。

## 推定と診断

返り値 `glm_model` は `Predictor`、`CoefficientModel`、`FittedValues`、`LikelihoodFit` に対応する。
`summary` には `converged` と `iterations` がある。更新前の線形予測子に対する
全ステップの最大変化が 10⁻⁹ 未満で収束とする。反復上限に達した結果は診断に残す。
未収束時は予測、検定、情報量規準を拒否する。完全分離やランク落ちには注意する。
二項の `observed` と `fitted` は成功割合で、尤度には各行の試行数を含める。
`n` は行数、`df` は行数から切片を含む係数の個数を引いたもの。正の残差自由度を必要とする。

- `linear` は学習時のオフセット込み、`weights` は最終反復の作業重み。
  `pearson` と `deviance_residuals` は分散パラメータで割る前の Pearson 残差と逸脱度残差。
- `glm_vcov`（`m.vcov`）は係数の共分散、`glm_inference`（`m.glm_table`）は係数表。
  カウントと二項では分散パラメータを 1 に固定して z 検定、正の連続量では
  Pearson 残差の二乗和を残差自由度で割って分散パラメータを推定し、t 検定を使う。
  `quasi_table` はカウントや二項でもこの後者の標準誤差と t 検定を使う。
  元の尤度を変えないため、準尤度モデル用の AIC は返さない。
- `glm_interval`（`m.mean_interval`）と `offset_interval` はリンク尺度で点ごとの
  区間を計算して平均の尺度へ戻す。`link_stderr` はリンク尺度。将来の観測値のばらつきは含めない。
- 正の連続量の `log_likelihood` は係数を固定して形状を最尤推定し、AIC などで
  1 パラメータを追加する。R の `glm` の分散の代入法とは異なるので、標準誤差と尤度を別々に照合する。
