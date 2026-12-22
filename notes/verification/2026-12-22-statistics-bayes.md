# 共役分布の更新と予測（2026-12-22）

[利用例と引数](../../examples/stats/bayes.md)を参照。`beta_model`、`gamma_model`、
`normal_model` は `ContinuousLaw` を実装する。事前分布も事後分布も同じ型で扱う。
事後平均と予測分布の引数は
[ベータ二項](https://bookdown.org/kevin_davisross/stat415-handouts/beta-binomial.html)、
[ポアソン](https://bookdown.org/kevin_davisross/stat415-handouts/poisson.html)、
[正規モデルの推定](https://www.statlect.com/fundamentals-of-statistics/normal-distribution-Bayesian-estimation)
のパラメータを Yulang の定義に合わせて計算した。

## 核の範囲

[StatisticsBayes.lean](../../lean/Yulang/StatisticsBayes.lean) の `failures` は
各標本で成功数が全体以下ならまとめた失敗数が失敗数の和になること、`counts` と
`categories` は加法的な更新を扱う。`precision` は正規の事後平均の補間、
`completeSquare` は結合した平均の式を仮定した平方完成、`predictive` は独立なノイズと
平均の分散を加えたときの係数の等式。`lake build --wfail Yulang.StatisticsBayes` と
個別の `lake env lean --trust=0` で監査した。6 件の依存の和集合は `propext`、
`Classical.choice`、`Quot.sound`。確率測度上の条件付け、擬似乱数の分布や有限精度の誤差、
Rust の実行と式の対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats bayes:: -- --test-threads=2`
  で 5 件が通過した。`TrialCounts` と `ContinuousLaw` 経由の計算、空列、ゼロ確率、
  分割して生成した乱数と一括の一致、不正な母数・件数・添字などを含む。
- [外部照合](../../tools/stats/check_bayes.py)で 95 件。R の `qbeta`、`qgamma`、
  `dnbinom`、`qt`、`dmultinom` と SciPy の周辺・予測分布、
  [ディリクレ多項分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.dirichlet_multinomial.html)
  を参照した。正規逆ガンマの尺度は事後の中心から直接二乗和を求め、実装の群内・群間分解と比較した。
  Python で同じ初期状態から一様乱数を作り、SciPy のガンマ・二項分位点で生成値と末尾の状態を照合した。
- `BayesianInference` の 12 メソッドを関数呼び出しと比較した。事後の区間は等裾に限定。
  ディリクレ密度は内点のみで、濃度が非常に小さいときは生成確率が 0 に丸まり得る。
