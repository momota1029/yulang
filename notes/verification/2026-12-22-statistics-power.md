# 検出力・非心分布の検査（2026-12-22）

[計画の例と前提](../../examples/stats/power.md)を参照。R の
[両側 t 検定](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/power.t.test.html)と
[比率差](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/power.prop.test.html)
では `strict=TRUE`、[分散分析](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/power.anova.test.html)
では均等割付を比較対象にした。必要件数は整数上で探索し、直前の検出力も返す。
両側 t の棄却域は非心 F の上側確率に変換した。Welch 検定と片側検定は含めない。

## 数値計算

[非心カイ二乗](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Chisquare.html)
と[非心 F](https://www.mathworks.com/help/stats/noncentral-f-distribution.html)
をポアソン混合として実装した。重みは最頻値から両側へ相対値が 1e-300 を下回るまで生成し、
範囲を切って正規化する。片側 10 万項を上限とした。下側と上側の累積重みを分けて保持する。
[不完全ガンマ](https://dlmf.nist.gov/8.8)と[不完全ベータ](https://dlmf.nist.gov/8.17)の
隣接次数間の確率差を漸化式で作る。下側確率は最後の項に、上側確率は最初の項に非負の
補正を加える。両者の和が 1 から 1e-7 以上ずれる場合は停止する。この検査は相対誤差を
保証しない。混合の打切りより小さい裾、非常に大きい自由度、浮動小数点の範囲外は対象外。
非心度ゼロでは中心分布に委譲する。

## 核の範囲

[StatisticsPower.lean](../../lean/Yulang/StatisticsPower.lean) の `byParts` と `normalized` は
有限和の変形、`balanced` は 2 群同数のときの係数、`anova` は群平均の分散と平方和、
`minimum` は目標達成の単調性を仮定した隣接 2 点と最小件数の関係。
`lake build --wfail Yulang.StatisticsPower`、個別の `lake env lean --trust=0` による
公理監査で 5 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
連続分布の解析、単調性、探索の停止、打切り・丸め誤差や実行系との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats power:: -- --test-threads=2`
  は 5 件。シフトした標準正規変数の二乗に帰着する例では、最小の正の binary64、
  上側確率約 7.62e-24、非心度ゼロ、密度の端点を含めた。
- [外部比較](../../tools/stats/check_power.py)は 235 件。分布は
  [SciPy ncx2](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.ncx2.html)
  と [ncf](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.ncf.html)
  および積分で 164 件、相対許容差 2e-10、絶対許容差 0。
  検出力は SciPy・列挙と 43 件、
  [statsmodels](https://www.statsmodels.org/stable/generated/statsmodels.stats.power.TTestIndPower.power.html)
  と 8 件、R と 20 件。R との比較は絶対許容差 2e-9。
- 非心 F（自由度 12, 1、非心度 65）の x=1e12 で、SciPy 1.18.1 と R 4.5.2 の密度は
  約 1.00420447e-18、Yulang は約 1.00447205e-18。補数を丸めて戻す場合の誤差と同程度になる。
  独立なカイ二乗変数 U（非心）と V（中心）から U/(12 V) を作り、U を固定した条件付き密度を
  `scipy.integrate.quad` で積分した値をこの 1 点の参照値とした。
  非心 t の反対側確率が NaN になる比較例も、分母を固定した二つの正規確率を積分した。
- ガイド 4 例と実行ファイル、追加の既定メソッド 4 個を検査した。
