# 群間比較と効果量の検査（2026-12-22）

[利用例と前提](../../examples/stats/effects.md)を参照。既存の検定から、全群の平方和、
分割表の周辺和、U と平均順位、試行数の検査を共用した。`TrialCounts` の実装・既定メソッド、
高階関数の利用は既存の言語機能に収まる。

## 核と検査の対応

[StatisticsEffects.lean](../../lean/Yulang/StatisticsEffects.lean) の `pairCount` と
`pairOrder` は上三角に対応するリストの長さと添字の向き、`dominance` は同順位が半分ずつ
U に寄与するときの符号付き比較数を扱う。`translated` は群平均から全体平均への平行移動、
`risk` は対数比の分散の一項、`sidak` は独立な棄却事象の確率を更新する式の代数部分。
`lake build --wfail Yulang.StatisticsEffects` と個別 `lake env lean --trust=0`
で 6 件の公理を検査した。依存の和集合は `propext`、`Classical.choice`、`Quot.sound`。
分布仮定、検定のサイズ・信頼区間の被覆率、浮動小数点や処理系との対応は範囲外。

## 実行した検査

- `cargo test --locked -p yu-core --features syntax --test script_stats effects -- --test-threads=2`
  で 5 件。独自の試行集計型、真偽値、集計表、ペアの向きと調整後の対応、0 件、同点、
  負の ω²、不適切な入力の停止を含む。
- [外部照合](../../tools/stats/check_effects.py) 3 関数の 81 件、既存検定の
  `check_inference.inference` の 86 件、追加のメソッドと関数の対応 25 件が通過。
  ガイド全体の公開値 384、型・role 27 とコード片 24 件を CLI で検査した。
- 全群の分散と調整後の順序は R の
  [pairwise.t.test](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/pairwise.t.test.html)、
  [p.adjust](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/p.adjust.html) で照合。
  [多重性](https://www.statsmodels.org/stable/generated/statsmodels.stats.multitest.multipletests.html)、
  [同等性](https://www.statsmodels.org/stable/generated/statsmodels.stats.weightstats.ttost_ind.html)、
  [比率差](https://www.statsmodels.org/stable/generated/statsmodels.stats.proportion.confint_proportions_2indep.html)
  は statsmodels を使った。Dunn の分散には SciPy の `tiecorrect` を使った別式を用いた。
  [比率の比](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.contingency.relative_risk.html)、
  [標本オッズ比](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.contingency.odds_ratio.html)、
  [分割表の関連](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.contingency.association.html)
  は SciPy の関数で、発生率は R の
  [poisson.test](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/poisson.test.html)
  および SciPy のガンマ分位点で照合した。
