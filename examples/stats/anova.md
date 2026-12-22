# 分散分析・共分散分析・反復測定

## 固定効果と条件内の差　`std::stats::anova`

[二元配置と反復測定の例](anova.yu)。関数に加えて `AnalysisOfVariance` のメソッドがある。
1 行を観測単位とする。欠測の除外はモデル間で同じ行を選んでから行う。
切片は自動で加える。階数が足りない配置や残差自由度がないモデルは扱わない。

### 二元配置

```yulang
use std::stats::methods::*

my a = ["u","u","u","u","u","v","v","v","v","v","v"]
my b = ["c","c","d","d","d","c","c","c","c","d","d"]
my y = [2,4,8,6,7,3,7,8,10,11,12]
my m = y.two_way_anova a b
say (m.type_i.sum_sq, m.type_ii.sum_sq, m.type_iii.sum_sq)
say m.type_iii.p_value
```

`two_way_anova first second y` は第 1 要因、第 2 要因、交互作用の順に検定する。
すべてのセルに観測が必要。`first` と `second` に各要因の水準が初出順に入る。
分母の誤差分散は交互作用を含む同じモデルから求める。

| 欄 | 調整に含める項 |
| --- | --- |
| `type_i` | その項より先に入れた項。要因の順に依存する |
| `type_ii` | 主効果は他方の主効果のみ。交互作用は両主効果 |
| `type_iii` | その項以外の全項。和が 0 の対比で、他方の水準を等しく重み付けする |

各表に `df`、`sum_sq`、`mean_sq`、`statistic`、`p_value`、`partial_eta_squared` と、
残差の自由度・平方和・平均平方（`residual_df`、`residual_ss`、`residual_ms`）がある。

### 回帰係数の同時検定と共分散分析

```yulang
use std::stats::methods::*

my x = [[0],[1],[2],[3],[0],[1],[2],[3]]
my g = ["a","a","a","a","b","b","b","b"]
my y = [1,2,4,4,2,4,5,9]
my report = x.ancova 0.95 g y
say (report.adjusted, report.lower, report.upper)
say report.test.p_value
say: x.parallel_slopes g y
my z = x.cross_features (g.treatment ["a","b"])
say: z.sequential_anova [1,1,1] y
say: (z.lm y).linear_hypothesis [[0,0,1,0],[0,0,0,1]] [0,0]
```

- `ancova level labels rows y` は傾きが共通のモデルで群の効果を検定する。
  `adjusted` は全標本の共変量の平均で評価した群別の平均。区間は点ごとの信頼区間。
  `parallel_slopes` は共変量と群の交互作用をまとめて検定する。群ごとに傾きを推定できる配置が必要。
- `nested_f_test reduced added y` は `reduced` の列を入れた後に `added` が説明する平方和を検定する。
  `sequential_anova widths rows y` は先頭からの列数を `widths` で区切って順に追加し、
  `partial_anova` は各ブロックを 1 つずつ除いて検定する。いずれも切片を列数に含めない。
- `linear_hypothesis contrast target fit` は `lm` または `weighted_lm` で
  `contrast` と係数ベクトルの積が `target` に等しいかを F 検定する。
  対比の各行は独立とし、先頭列は切片に対応する。

### 同じ対象を複数条件で測る

```yulang
use std::stats::methods::*

my scores = [[6,8,10,8],[5,7,8,11],[6,6,8,8],[9,12,10,9],[7,13,14,13],[4,6,6,11]]
say scores.mauchly_test
my test = scores.repeated_anova
say (test.p_value, test.gg.p_value, test.hf.p_value)
say scores.paired_comparisons.adjusted
```

`repeated_anova` は 1 行が 1 対象、1 列が 1 条件の一要因反復測定。3 対象以上、2 条件以上で、
すべての対象を同じ条件で測る。`gg`、`hf`、`lower_bound` は Greenhouse–Geisser、
Huynh–Feldt、下限で補正した自由度と p 値。`sphericity_epsilon` は補正係数のみを返す。
係数の上限は 1。偏 η² と一般化 η² のうち、後者の分母は対象間の平方和も含む。
`mauchly_test` は球面性の検定で、3 条件以上、条件数以上の対象、対比の非特異な散布行列が必要。
`paired_comparisons` は条件の全組に対応のある t 検定を行う。差の向きは
`first` 列 − `second` 列で、`p_value` が補正前、`adjusted` が Holm 補正後。
