# 時系列の差分を取る前に

## 単位根と定常性　`std::stats::stationarity`

[ラグ選択の実行例](stationarity.yu)では等間隔、時刻順、欠測なしの数値列を使う。
ADF は単位根があること、KPSS は水準またはトレンドの周りで定常であることが帰無仮説。
どちらも棄却できない場合には標本の長さや検出力、両方を棄却する場合には構造変化や
指定したトレンドを点検する。いずれも差分の要否を機械的に決めるものではない。

```yulang
use std::stats::methods::*

my x = [0,4,3,5,4,8,10,1,1,1,0,3,1,4,3,8,2,4,7,9,2,1]
my a = x.adf_bic 4
my b = x.kpss_auto
say (a.lag, a.statistic, a.critical)
say (b.lag, b.statistic, b.p_lower, b.p_upper)
```

### 拡張 Dickey–Fuller 検定

`adf_test lag xs` では一階差分を応答に取り、前時点の水準、過去 `lag` 個の差分と切片を
使って回帰する。`adf_no_constant` は切片を含めず、`adf_trend` は切片と線形トレンド、
`adf_quadratic` はさらに 2 次の項を使う。`lag` は 0 以上。`level_coefficient` は
前時点の水準の係数で、`statistic` はそれを `stderr` で割った値である。

- `adf_aic`、`adf_bic` は切片あり、`adf_trend_aic`、`adf_trend_bic` は切片と線形トレンドあり。
  第 1 引数はラグの上限。候補 0 から上限までの `criteria` を、同じ `comparison_n` 行で比較する。
  最小の候補（同点なら短い方）を選択し、選んだ `lag` に対する全 `n` 行で当て直す。
- `p_value` は [MacKinnon (1994)](https://econpapers.repec.org/article/besjnlbes/v_3a12_3ay_3a1994_3ai_3a2_3ap_3a167-76.htm)
  の漸近近似。`critical` は [MacKinnon (2010)](https://ideas.repec.org/p/qed/wpaper/1227.html)
  の有限標本補正を含む 1%、5%、10% 点である。どちらも単一系列用。小標本では
  漸近 p 値の判定とずれることがある。統計量が対応する臨界値より小さいと棄却する。

### KPSS 検定

`kpss_test lag xs` は平均、`kpss_trend lag xs` は切片と線形トレンドを除く。
`kpss_auto xs`、`kpss_trend_auto xs` は残差の自己共分散から打ち切りラグを決める。
`long_run_variance lag xs` は平均を除いた系列の長期分散を Bartlett 窓で推定し、
ラグ 0 では分母を標本数とした分散を返す。

```yulang
use std::stats::stationarity::*

my x = [2,5,6,4,7,3,9,6,5,7,9,10,7,12,15,13]
say: adf_trend 1 x
say: kpss_trend_auto x
say: long_run_variance 2 x
```

`critical` は 10%、5%、2.5%、1% 点で、統計量が大きい側で棄却する。
`p_value` は表の範囲内で線形補間する。範囲を外れると表の端の値を返し、
`p_lower` と `p_upper` はそれぞれ 0–0.01 または 0.10–1 の範囲を示す。
これは [statsmodels の KPSS](https://www.statsmodels.org/stable/generated/statsmodels.tsa.stattools.kpss.html)
と同じ臨界値表を使う近似である。`StationarityTests` で同名のメソッドをまとめて導入できる。
