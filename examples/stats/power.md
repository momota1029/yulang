# 検出力と必要な標本数

[分析の手順に戻る](README.md) ・ [実行例](power.yu)

## 計画を値として使う　`std::stats::power`

平均の差 0.5、共通標準偏差 1、有意水準 5% の両側 t 検定を計画する。
1 群あたり 63 件で検出力は約 0.7952、64 件で約 0.8015 になる。
目標を満たす最小の整数は 64 で、必要な総数は 128 件。

```yulang
use std::stats::power::*
use std::stats::methods::*

my trial = two_sample_t_design 0.05 0.5 1
say: trial.power_at 64
say: trial.powers [32,63,64,96]
my result = trial.sample_size 0.8
say (result.n, result.power, result.previous)
```

`StudyPlanning` の `plan.powers sizes` は `powers plan sizes`、`plan.sample_size target` は
`sample_size target plan` に対応する。`n` は最初に目標を満たす件数、
`power` はその検出力、`previous` は 1 件少ない場合の検出力を包む `opt float`。
`n` が計画の最小件数なら `nil` になる。

| 計画を作る式 | 件数を渡して検出力を直接得る式 | `n` の意味 |
| --- | --- | --- |
| `t_design alpha delta sd` | `t_power alpha delta sd n` | 1 標本の件数、またはペア数。対応がある場合は差の標準偏差を指定 |
| `two_sample_t_design alpha delta sd` | `two_sample_t_power alpha delta sd n1 n2` | 等分散を仮定。計画では各群 `n`、直接計算は異なる件数も可 |
| `normal_design alpha delta sd` | `normal_power alpha delta sd n` | 母標準偏差が既知の 1 標本 |
| `anova_design alpha k between within` | `anova_power alpha k between within n` | 一元配置分散分析の各群。群平均の分散 `between` の分母は `k-1` |
| `means.design_for_means alpha within` | `means.power_for_means alpha within n` | 同上。想定した群平均の列から群数と分散を求める |
| `proportion_design alpha p1 p2` | `proportion_power alpha p1 p2 n` | 比率差の各群。連続性補正なしの正規近似。少なくとも一方の分散が正 |
| `chisq_design alpha df w` | `chisq_power alpha df w n` | 全件数。Cohen の `w` から非心度 `n*w²` を求める |

平均差と比率差は両側の棄却域を使い、R の `strict=TRUE` に合わせる。真の差がゼロなら
検出力は有意水準と同じ。分散分析やカイ二乗検定は右側棄却とする。
一般の F 検定では `f_power alpha df1 df2 ncp` に自由度と非心度を与える。

### 独自の割付や検出力曲線

`design minimum f` は関数 `f` を `power_curve` に包む。次の 1 対 2 の割付では
第 1 群の件数を探索する。結果は 48 件と 96 件で総数 144 件。

```yulang
use std::stats::power::*
use std::stats::methods::*

my trial = design 2: \n -> two_sample_t_power 0.05 0.5 1 n (2*n)
my result = trial.sample_size 0.8
say (result.n, result.n*2)
```

既に検出力の表がある場合は、`PowerCurve` を実装することもできる。この例では表の
末尾以降を最後の値で一定に保つ。`minimum_n` と `power_at` を定義すれば
`sample_size` から呼べる。

```yulang
use std::stats::methods::*
use std::stats::power::*
struct pilot {first:int, values:list float} with:
    impl PowerCurve:
        pub plan.minimum_n = plan.first
        pub plan.power_at n =
            my i = n-plan.first
            my size = builtin::length plan.values
            if i < size: plan.values[i] else: plan.values[size-1]

my data = pilot {first:30, values:[0.74,0.76,0.79,0.80,0.82]}
say: data.sample_size 0.8
```

`alpha` と目標は 0 より大きく 1 より小さい値を指定する。探索は同じ `n` に同じ値を返し、
件数に対し単調非減少な検出力を前提とする。標本数の上限は 2⁵² 件。
目標を挟めなければ停止する。シミュレーションの乱数を毎回引き直す曲線や、
離散検定で棄却域が切り替わり検出力が下がる曲線は `powers` で候補を個別に評価する。

## 非心分布　`std::stats::noncentral`

`noncentral_chi_squared df ncp` と `noncentral_f df1 df2 ncp` は
[連続分布](README.md#分布を値として使うstdstatslaws) と同じ `continuous_law` を返す。
自由度は正、非心度 `ncp` は非負。非心度ゼロでは中心分布を使う。
同じ分布を繰り返し評価するときは、分布を束縛してポアソン混合の重みを再利用できる。

```yulang
use std::stats::noncentral::*

my alternative = noncentral_chi_squared 1 4
say (alternative.cdf 4, alternative.sf 144)
my f = noncentral_f 2 12 5
say (f.pdf 3, f.ppf 0.95)
```

| 分布 | 密度 | 下側確率 | 上側確率 | 分位点 |
| --- | --- | --- | --- | --- |
| 非心カイ二乗 | `dnchisq` | `pnchisq` | `snchisq` | `qnchisq` |
| 非心 F | `dncf` | `pncf` | `sncf` | `qncf` |

関数では分布の引数の後に観測値を置く。分位点のみ最後の引数は 0 と 1 の間の確率。
例えば `sncf 2 12 5 3` は上の `f.sf 3` に対応する。
混合の片側に 10 万項を超える場合や、級数の収束・精度を確保できない場合は停止する。
[照合内容と限界](../../notes/verification/2026-12-22-statistics-power.md)も参照。
