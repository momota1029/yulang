# 連続分布の推定と再推定による適合度検査（2026-12-22）

[利用例](../../examples/stats/fitting.md)と[推定の実装](../../lib/std/stats/fitting.yu)。
対象は独立同分布を仮定した欠損・打ち切りのない 1 変量の標本。
[`MASS::fitdistr`](https://stat.ethz.ch/R-manual/R-devel/library/MASS/html/fitdistr.html) と
[SciPy の `fit`](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.rv_continuous.fit.html)
を照合先とした。位置の固定や率・尺度の読み替えは分布ごとに指定した。

## 数値計算

- ガンマの形状 a は log a − ψ(a) = log(mean x) − mean(log x) を二分法で解く。
  右辺は平均からの相対差 d について d − log(1+d) を平均する。
  平均の周りで一次の項が消えることを使い、`center` が保存する小さな残差を渡す。
  逆ガンマでは最小値で正規化した逆数を用いる。
- ベータでは推定平均と標本平均の差、形状の和の 2 変数でスコアを解く。
  `trigamma_gap` は x ψ′(x) − 1 を大きい x で直接展開する。
  [DLMF §5.11](https://dlmf.nist.gov/5.11) と [§5.15](https://dlmf.nist.gov/5.15) を参照。
- [ワイブルの推定方程式](https://faculty.washington.edu/fscholz/Papers/WeibullTutorial.pdf#page=5)に
  対数観測値を、[最大値型ガンベル](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.gumbel_r.html)
  には符号を反転した観測値を使う。どちらも最大値を引き、幅で割り、指数重み付きの平均に帰着させた。
  [ロジスティック](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Logistic.html)と
  [対数ロジスティック](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.fisk.html)
  は標準化残差の平行移動と倍率の連立方程式を解く。
- `parametric_gof` は [SciPy の検定手順](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.goodness_of_fit.html)
  に沿い、標本の生成ごとに推定器を呼び直す。乱数は Yulang の種を明示する既存の列を使う。
  `lilliefors` では正規分布の標準偏差に分母 n−1 の分散を使う。

## 検査

[統合検査と同じ参照環境](2026-12-22-statistics-integration.md)で個別に実行した。
比較の入口は `tools/stats/compare.py`。R との比較は `--r-packages`、多倍長は `--mpmath` を付ける。

- [`check_fitting.py`](../../tools/stats/check_fitting.py) の `continuous_fits` 361 件と
  `r_fits` 24 件。パラメータ、対数尤度、情報量規準、返された分布の密度・両裾・分位点などを照合した。
  R の数値最適化を伴うガンマ、ロジスティック、ワイブルとの相対許容差は 5×10⁻⁵。
- `precise_fits` 31 件。mpmath 100 桁でベータ、ガンマ、逆ガンマのスコアを直接解いた。
  `[1.0,1.0000000000000002]` でガンマ形状は約 8.113×10³¹。
  対数正規の小さな標準偏差と、ワイブルの極端な尺度比での確率、密度、分位点も含む。
- [`check_refit.py`](../../tools/stats/check_refit.py) の `refitting` 36 件。
  Python 側で同じ一様列を再構成し、SciPy の逆関数から 6 組の模擬実験を行った。
  統計量、p 値、観測数、同点を含む超過数、最終の種、反復ごとの値が一致した。
- `cargo test --locked -p yu-core --features syntax --test script_stats fitting:: -- --test-threads=2`
  が 5 件通過。関数を含む分布をそのまま表示する式は実行前に拒否されるため、異常系では
  `summary` を取り出し、各入力で期待する `Abort` の理由を調べた。
  `check_methods.py` の対象 23 件で関数とメソッドの出力が一致し、ガイドの 3 例と `fitting.yu` が動作した。

## 核での扱い

[`StatisticsFitting.lean`](../../lean/Yulang/StatisticsFitting.lean) は平均周りの平方和、
尺度や率の方程式、連立一次方程式の増分、重み付き分散、AIC の差、再推定と順位の範囲を扱う。
`lean/` で `lake build --wfail Yulang.StatisticsFitting` が通過し、`lake env lean --trust=0` で
11 件の `#print axioms` の依存が `propext`、`Classical.choice`、`Quot.sound` の範囲であることを確認した。
最尤解の存在・一意性、反復の収束、浮動小数点誤差の上限、検定の有意水準の保証は含まない。
