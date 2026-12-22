# 操作変数による回帰

## 二段階最小二乗法　`std::stats::iv`

[操作変数が 2 本の例](iv.yu)。
`iv_simple x z y` は内生変数 `x` と操作変数 `z` が各 1 列で、応答が `y`。
切片は自動で加わる。`iv_model` は `Predictor`、`CoefficientModel`、
`FittedValues` に対応する。係数と予測は元の構造方程式の単位で扱う。

```yulang
use std::stats::iv::*

my x = [1,3,2,5,6,8,8,10]
my y = [2,6,3,6,8,12,16,12]
my z = [0,1,2,3,4,5,6,7]
my fit = iv_simple x z y
say fit.summary
say: fit.predict [[3],[4]]
say: fit.anderson_rubin [1]
```

`iv_fit controls endogenous instruments y` は、方程式に含める外生変数、
内生変数、方程式から除外した操作変数の 3 行列を受け取る。
係数は切片、外生変数、内生変数の順。予測用の各行には外生変数と内生変数をこの順に与える。
`iv_first_stage controls endogenous instruments` は各内生変数を外生変数と操作変数に回帰し、
予測値、残差、係数、除外した操作変数の部分 R² と同時 F 検定を返す。
係数の行と `partial_r_squared`、`statistic`、`p_value` の要素は内生変数の列順。
`.first_df` は第一段階の残差自由度。操作変数が内生変数より少ない場合、
射影した説明変数が一次従属の場合、部分 R² が 10⁻²⁴ 以下の場合は当てはめを止める。
この下限は数値的なゼロの判定にのみ使う。

```yulang
use std::stats::iv::*
use std::stats::methods::*

my w = [[2],[3],[0],[1],[2],[4],[1],[2]]
my d = [[1],[3],[2],[5],[6],[8],[8],[10]]
my z = [[0,0],[1,0],[2,1],[3,0],[4,2],[5,1],[6,0],[7,1]]
my y = [2,6,3,6,8,12,16,12]
my m = d.iv_fit w z y
say: m.robust_report 0.95
say m.sargan
say m.wu_hausman
```

`iv_vcov` は等分散を仮定した共分散。`.table level` はその標準誤差を使う。
`iv_hc0` と `iv_hc1` は不均一分散に対応し、後者は n / 残差自由度で補正する。
`iv_robust_table`（`.robust_report`）は HC1 と t 分布による係数表。
`iv_cluster keys model` は 1 方向のクラスタ補正、`iv_hac lag model` は
指定ラグまでの Bartlett 重みで系列相関を扱う。これらの計算では射影後の説明変数と、
観測された説明変数で計算した構造方程式の残差を組み合わせる。

`sargan_test`（`.sargan`）は過剰識別制約の検定。除外した操作変数が
内生変数より多い場合に限る。`wu_hausman_test`（`.wu_hausman`）は
全内生変数の外生性を、第一段階の残差を加えた F 検定で調べる。
`anderson_rubin_test null controls endogenous instruments y` は内生変数の係数を
`null` に固定し、調整後の応答で除外した操作変数の同時 F 検定を行う。
第二段階が推定できなくても呼び出せる。いずれも通常の等分散の検定で、
頑健な係数表を選んでも検定の仮定は変わらない。操作変数の妥当性は
除外制約や独立性など、設計上の根拠から別途検討する。
`std::stats::methods` の `InstrumentalRegression` は内生変数をレシーバにとる。
