# 共分散・Hotelling の T² の検査（2026-12-22）

[利用例と適用条件](../../examples/stats/covariance.md)を参照。
[縮小先](https://scikit-learn.org/stable/modules/generated/sklearn.covariance.shrunk_covariance.html)
は対角の平均を掛けた単位行列。
[Ledoit–Wolf](https://scikit-learn.org/stable/modules/generated/sklearn.covariance.ledoit_wolf.html)
では各中心化行の外積と最尤共分散との差を取ってから二乗した。
[OAS](https://scikit-learn.org/stable/modules/generated/sklearn.covariance.OAS.html)
では scikit-learn の式で 2/p の補正を省略した版に合わせた。
4 次の量を計算する前に中心化行列を最大絶対値で割る。1 変量では縮小率 0、
2 変量以上で縮小先との差が 0 なら Ledoit–Wolf は 0、OAS は 1 とする。
行列の値はいずれの縮小率でも同じとなる。

[1 標本](https://www.statsmodels.org/stable/generated/statsmodels.stats.multivariate.test_mvmean.html)
と[独立 2 標本](https://www.statsmodels.org/stable/generated/statsmodels.stats.multivariate.test_mvmean_2indep.html)
の T² は共分散の Cholesky 分解で評価。共分散の残差自由度を d、変量の個数を p とすると
F 統計量は T² の (d−p+1)/(dp) 倍。信頼楕円体の射影では同じ換算を逆に使う。

## 核と検証

[StatisticsCovariance.lean](../../lean/Yulang/StatisticsCovariance.lean) の `combine`・`trace`・
`deviation` は縮小した対角の和と目標との差、`oas` は正規化した式と元の式の分子・分母、
`pool`・`effectiveSize` は 2 標本の係数、`oneDimension` は 1 変量の統計量、
`region` は自由度による区間幅の換算を扱う。`lake build --wfail Yulang.StatisticsCovariance`、
個別の `lake env lean --trust=0` による 8 件の監査で公理は `propext`、`Classical.choice`、
`Quot.sound` の範囲内。推定量の統計的性質、正定値性、F 分布への帰着や実行系との対応は対象外。

- `cargo test --locked -p yu-core --features syntax --test script_stats covariance:: -- --test-threads=2` の
  5 件。分母、列数が多いデータ、1 変量で既存の t 検定・区間との一致、射影、特異な入力など。
- [外部比較](../../tools/stats/check_covariance.py) 173 件。縮小推定は scikit-learn と 56 件。
  6 行 9 列、尺度を 1e-90 倍、1e90 倍にしたデータを含み、4 乗での範囲超過を避けるため
  参照側は尺度を戻してから計算した。偏相関・精度行列などは NumPy と 9 件。偏相関では
  比較対象の 2 列から他の列への回帰成分を除いた残差の相関を使った。
  T² は statsmodels と SciPy で 3 種類の次元・3 種類の検定・各 12 項目を照合した。
- ガイド 3 例、実行ファイル、既定メソッドの追加 12 個を検査した。
