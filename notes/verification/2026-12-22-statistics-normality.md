# 正規性検定と正規分布の対数確率（2026-12-22）

[使い分け](../../examples/stats/gof.md)と[実装](../../lib/std/stats/normality.yu)を参照。
[R の Shapiro–Wilk 検定](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/shapiro.test.html)と
[正規スコアを用いる近似](https://alexkowa.github.io/EnvStats/articles/distribution-diagnostics.html)
を参照した。n = 3 は隣り合う二つの差から角度を計算する。
n ≥ 4 では対称な重みを片側だけ作り、投影した残差から 1−W を求める。
Shapiro–Francia では Blom の正規分位点を使い、別の変換で校正する。
[`nortest`](https://cran.r-project.org/web/packages/nortest/nortest.pdf) と同様に
推定した正規分布を使う二つの経験分布検定には標本数補正を加える。
[正規分布の対数確率](https://docs.scipy.org/doc/scipy/reference/generated/scipy.special.log_ndtr.html)
では上側標準化値 8 以上の領域に [連分数](https://dlmf.nist.gov/7.9)を使う。

[歪度](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.skewtest.html)
と[尖度](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.kurtosistest.html)は
[両成分の変換](https://www.ncss.com/wp-content/themes/ncss/pdf/Procedures/NCSS/Normality_Tests.pdf)
を用いた。SciPy 1.18.1 では `skewtest` に 1 から 12 までを渡すと、標本歪度が 0 でも
z が約 1.031448 となった。末尾だけ ±10⁻⁸ 変化させると z は約 ±2.106×10⁻⁹。
Yulang では奇関数 asinh の連続な拡張に従い、対称な入力で歪度が 0 なら z = 0、
p = 1 とする。ここは SciPy の観測値と異なり、K² にも影響する。

## 核と実行

- [StatisticsNormality.lean](../../lean/Yulang/StatisticsNormality.lean) の `pair` は対の中心の相殺、
  `normalize` は再尺度化の式の下での重みの規格化、`residualTerm`・`residual` は射影残差の
  展開と比の等式、`triple` は 3 点での恒等式、`reflected` は歪度成分の符号を反転した場合の二乗和。
  `lake build --wfail Yulang.StatisticsNormality` と個別の `lake env lean --trust=0` を実行した。
  6 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。近似の分布、
  p 値の精度、Yulang の実行との対応は未証明。
- `cargo test --locked -p yu-core --features syntax --test script_stats normality:: -- --test-threads=2`
  は 5 件。定数列・両端の標本数、10⁻²⁰⁰ 程度の尺度、大きなオフセット、反射、打ち切りを検査した。
- [比較スクリプト](../../tools/stats/check_normality.py)で 20 標本を SciPy、R 4.5.2、
  `nortest` 1.0-4 と比較した 272 件に加え、n = 5000 の等間隔列 6 件、対数確率の列 4 件を検査。
  5,000 点の W と W′ では約 9.41×10⁻³⁷ と 2.72×10⁻³⁵ の p 値を絶対許容差 0 で比較した。
  追加した既定メソッド 7 個、ガイドの例と実行ファイルも検査した。
