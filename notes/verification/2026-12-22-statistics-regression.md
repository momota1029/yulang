# 回帰の削除診断・共分散・正則化の検査

[利用方法と計算規約](../../examples/stats/regression.md)、
[診断](../../lib/std/stats/diagnostics.yu)、[正則化](../../lib/std/stats/regularized.yu)。

## 核での扱い

[統合設計](../design/2026-12-15-unified-inference.md) §6 と §8 以降の解決済みの適用、
反復、添字による更新と[配列の演算](../../spec/04b-arrays.md)を組み合わせる。
既存の `qr_update` で上三角行列を求め、`R'` に対する前進代入を使う。
新しいプリミティブやモデル固有の型は導入していない。

[StatisticsRegression.lean](../../lean/Yulang/StatisticsRegression.lean) を
`lake build --wfail Yulang.StatisticsRegression` で検査し、[Audit.lean](../../lean/Audit.lean)
に加えた各定理の公理出力を `lake env lean --trust=0` で個別にも検査した。

| 定理 | 量化した対象と計算 |
| --- | --- |
| `influence` | 随伴関係と転置作用素の単射性、指定した連立方程式の解を仮定し、係数の変化に必要な内積を二つの転置解の内積に置き換える |
| `deleted`、`downdate` | `(1-h) press = y-fitted` を満たす残差を使う。正規方程式と予測の線形性、元の解と更新方向の式を仮定すると、更新後の係数は一行を除いた正規方程式を満たす |
| `cook` | 削除後の残差と予測変化の平方和についての二つの等式から、Cook 距離を通常の残差で表す等式を得る |
| `augment` | 対角に置く値の二乗を罰則係数とすると、1 行を加えたときの残差平方和の増分は 1 係数の Ridge 罰則に等しい |
| `coordinate` | 一つの係数を更新したときの各行の残差平方差を展開する |

`influence` は公理なし。他の 5 定理は `propext`、`Classical.choice`、`Quot.sound` に依存する。
削除した後のランク、座標降下法全体の収束、確率的な検定の妥当性、Rust での丸めを証明したものではない。

## 独立な照合

[check_regression.py](../../tools/stats/check_regression.py) では、次をそれぞれ比較した。

- NumPy で行ごとに訓練データを作り直し、`lstsq` で再推定した予測値・削除残差・Cook 距離・DFFITS。
  各説明変数を残りの説明変数で回帰した VIF、元の単位での対比と標準誤差も比べた。
- [R の influence.measures](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/influence.measures.html)
  と [logLik](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/logLik.html) の通常・重み付き回帰。
  パラメータ数には誤差分散を含めた。
- [statsmodels の係数共分散](https://www.statsmodels.org/stable/generated/statsmodels.regression.linear_model.RegressionResults.html)、
  [cluster](https://www.statsmodels.org/stable/generated/statsmodels.stats.sandwich_covariance.cov_cluster.html)
  と Bartlett 窓の HAC。通常と重み付きで、直接の再推定・R を含めて計 66 項目を照合した。
- scikit-learn の [Ridge](https://scikit-learn.org/stable/modules/generated/sklearn.linear_model.Ridge.html) と
  [ElasticNet](https://scikit-learn.org/stable/modules/generated/sklearn.linear_model.ElasticNet.html)
  の目的関数の違いを考慮した。35 行 6 列と 9 行 17 列で係数・予測等を比べた。35 行の例では
  6 候補を同じ分割にかけ、各分割の MSE と最良の候補の再推定結果を含めて計 57 項目を照合した。
- `cargo test --locked -p yu-core --features syntax --test script_stats regression -- --test-threads=2` で
  [独立に手計算できる例や拒否条件の 5 件](../../crates/yu-core/tests/script_stats/regression.rs)が通った。
