# どの群にどれだけ差があるか

## 平均差と同時信頼区間　`std::stats::comparisons`

[実行例](comparisons.yu)は独立な 3 群の平均を比較する。[通常のペアごとの検定](effects.md)と
同じく、差は `first` 番の平均から `second` 番の平均を引いた値とする。添字は 0 始まり。

```yulang
use std::stats::methods::*

my groups = [[3,5,5,8],[7,7,12,15],[15,18,19,21]]
my result = groups.tukey_hsd 0.95
say (result.first, result.second, result.estimate)
say (result.lower, result.upper, result.p_value)
my unequal = groups.games_howell 0.95
say (unequal.df, unequal.p_value)
```

`estimate` は組 (0,1)、(0,2)、(1,2) の順に −5、−13、−8 となる。
`tukey_hsd` の組 (0,1) の区間は約 [−10.82, 0.82]。この区間には差が 0 の場合も含まれる。
ほかの 2 組の区間は上端も負である。

| 関数 | 仮定と計算 |
| --- | --- |
| `tukey_hsd level groups` | 正規性と共通の群内分散を仮定し、全群を通じた残差平均平方を使う。標本数が異なる場合は Tukey–Kramer 法 |
| `games_howell level groups` | 各群の標本分散を使い、組ごとに Welch–Satterthwaite の自由度を求める。異分散での同時推論は近似。各群に少なくとも 2 観測が必要 |

`stderr` は平均差の標準誤差、`statistic` は `√2 × |estimate| / stderr`、
`df` は残差分散の推定に対応する自由度。`p_value` は全組を考慮して調整済み。
`lower` と `upper` は同じ水準 `level` の同時信頼区間に対応する。
いずれも独立な標本の比較に使う。同じ対象を複数回測った場合は
[反復測定と対応のある比較](anova.md)を参照。

### あらかじめ決めた平均の組合せ

```yulang
use std::stats::comparisons::*

my groups = [[3,5,5,8],[7,7,12,15],[15,18,19,21]]
my weights = [-1,0.5,0.5]
say: group_contrast 0.95 weights groups
say: scheffe_contrast 0.95 weights groups
```

第 2 群と第 3 群の平均を同じ重みでまとめ、第 1 群を引くと、推定値は 9 になる。
重みは入力順に群ごとに 1 個、総和は 0 とする。全係数が 0 の対比は定義しない。
いずれの方法も共通の群内分散を仮定する。

- `group_contrast` は指定した 1 個の対比を両側 t 検定で調べる。例の 95% 信頼区間は約 [4.92, 13.08]。
- `scheffe_contrast` は取り得るすべての対比について同時に推論する。
  検定統計量は t 値の二乗を「群数 − 1」で割った F 値で、分子の自由度は群数 − 1、
  分母は `df`。例の区間は約 [3.73, 14.27]。

以上の 4 関数は `std::stats::methods` の `MultipleComparisons` からも呼べる。
[等分散・異分散の比較](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.tukey_hsd.html)、
[全組の平均差](https://stat.ethz.ch/R-manual/R-patched/library/stats/html/TukeyHSD.html)、
[任意の対比の保護](https://www.itl.nist.gov/div898/handbook/prc/section4/prc472.htm)も参照。

### スチューデント化範囲の分布

```yulang
use std::stats::comparisons::*

my law = studentized_range 3 9
my q = law.ppf 0.95
say (q, law.sf q)
say: law.between 2 4
```

`studentized_range k df` は独立な標準正規変数 `k` 個の最大値と最小値の差を、
独立な自由度 `df` のカイ二乗変数を `df` で割った値の平方根で割った分布。
群数 `k` は 2 以上の整数、`df` は 1 以上の実数で、正の無限大なら分母を 1 とする。
[分布の共通操作](README.md)のほか、密度 `dtukey k df x`、累積確率 `ptukey k df x`、
上側確率 `stukey k df x`、分位点 `qtukey k df p` も使える。`0 < p < 1` とする。

2 群では t 分布の絶対値を √2 倍した分布を使う。3 群以上では最小値を固定して
残りの正規変数を積分し、さらに分母の対数を等間隔に取って平均する。
同じ群数・自由度で繰り返す場合、分布を一度だけ作ると積分用の表を再利用できる。
分母で割る前の範囲が 16 以上なら近似で上側確率を 0 とするなど、数値積分と補間には打ち切りがある。
極端な裾の値が 0 と表示されても数学的な確率が 0 とは限らない。
