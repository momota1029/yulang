# 右打ち切りのある時間を解析する

[実行例](survival.yu) ・ [統計ガイド](README.md)

## 生存曲線とその不確かさ　`std::stats::survival`

```yulang
use std::stats::methods::*

my times = [1,2,2,3,5]
my flags = [true,true,false,true,false]
my fit = times.kaplan_meier flags
say (fit.times,fit.survival)
say (fit.at_risk 2,fit.survival_at 2)
say: fit.survival_interval 0.95
say: fit.rmst_interval 0.95 4
say: times.concordance flags [4,3,3,1,0]
```

時間は非負で、`true` はイベント、`false` は右打ち切りを示す。時点 2 の直前は
4 人がリスク集合にいる。その時点のイベント 1 人と打ち切り 1 人をともに含めて
生存確率を更新する。時点 2 での生存確率は 0.8 × 3/4 = 0.6。
`SurvivalAnalysis` は `std::stats::methods` から開ける。

| 関数 | 内容 |
| --- | --- |
| `at_risk fit t` | 時点 t のイベントと打ち切りを取り除く前の人数 |
| `cumulative_hazard_at fit t` | 時点 t までの Nelson–Aalen 累積ハザード |
| `survival_quantile p fit` | S(t) が初めて 1−p 以下になる時点。0 < p ≤ 1。到達しなければ nil |
| `survival_interval level fit` | Greenwood の標準誤差と log(−log(S)) 尺度で求めた各時点の区間。S が 0 と 1 のときは両端ともその値とする |
| `restricted_mean tau fit` | 0 から tau までの階段状の生存曲線の下の面積（制限平均生存時間） |
| `rmst_interval level tau fit` | 同じ平均、標準誤差、正規近似の区間。端点を 0 や tau で打ち切らない |

tau には最終観測時点までの値を指定する。例の tau = 4 では面積は
1 + 0.8 + 0.6 + 0.3 = 2.7。打ち切りを含む記録時間の平均とは異なる。
2 群の対数順位検定は `times.logrank flags other_times other_flags` からも呼べる。

### 自作の曲線と共通の計算

```yulang
use std::stats::survival::*
use std::stats::methods::*

struct lifetime {span:float} with:
    impl SurvivalCurve:
        pub s.survival_probability t = if t < s.span: 1.0-t/s.span else: 0.0

my curve = lifetime {span:8}
say: curve.survival_values [0,2,4,8]
say: curve.conditional_survival 2 5
my step = step_survival [1,3,5] [0.7,0.6,0.5]
say: step.survival_values [0,1,2,4]
```

`SurvivalCurve` は `survival_probability t` で時点 t の生存確率を返す。
`step_survival times probabilities` は狭義単調増加する時点と単調非増加の生存確率から、
`as_survival_curve fit` は Kaplan–Meier の推定結果から `step_curve` を作る。
最初の時点より前は 1、観測後は最後の段の値を返す。
`survival_values curve times` は各時点でこの確率を返す。
`conditional_survival curve start stop` は start ≤ stop、S(start) > 0 のとき
S(stop)/S(start) を返す。

### 競合するイベントと順位の予測

```yulang
use std::stats::methods::*

my times = [1,1,1,2,3]
my codes = [1,2,0,2,1]
my a = times.cumulative_incidence 1 codes
my b = times.cumulative_incidence 2 codes
say (a.times,a.incidence,b.incidence,a.survival)
```

`cumulative_incidence cause times codes` は競合リスクがあるときの原因別累積発生確率。
0 は打ち切り、正の整数はイベントの種類。時点ごとに全原因を合わせた生存確率と、
各原因の累積発生確率を足すと、丸めの範囲で 1 になる。

`concordance times flags scores` は大きな値が早いイベントを予測する向きの
Harrell の C と、比較可能な対・一致・不一致・予測値の同点の各件数を返す。
同時刻のイベント同士は除き、同時刻のイベントと打ち切りは比較する。
予測値の同点は 0.5 件分の一致として扱う。`concordance_index` では係数だけを取得する。
比較可能な対がないときは停止する。
