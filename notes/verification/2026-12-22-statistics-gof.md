# 連続分布と標本の比較（2026-12-22）

[ガイド](../../examples/stats/gof.md)と[実装](../../lib/std/stats/gof.yu)を参照。
[`ppoints`](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/ppoints.html) と
[`ks.test`](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/ks.test.html) を
確率点および両側 1 標本検定の計算法の選択に使った。
パラメータは標本の観測前に指定する。同値がある場合は結果に印を付ける。
[Cramér–von Mises](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.cramervonmises.html)
と [Anderson–Darling](https://www.itl.nist.gov/div898/handbook/eda/section3/eda35e.htm)
は指定した分布からのずれだけを返す。

## 有限標本の両側確率

D < 1/2 の場合、独立な一様変数の順序統計量に対する上下限を時刻順に調べる。
切断点 s までに c 個を観測し、違反がなければ、残る n−c 個は区間 (s,1) にある。
次の点 t までの増分は成功確率 (t−s)/(1−s) の二項分布に従う。
区間外の個数に移った確率をその場で加算する。余分に数えることを避けるため
次の切断点へ渡すのは違反前の状態だけ。同じ時刻の境界では増分が 0 になる。
n ≤ 1000 のとき、大きい方の底から二項確率を計算すれば初項が 2⁻¹⁰⁰⁰ 以上になる。
作業用の確率列は O(n)、切断点ごとに起点と終点を列挙するので最悪 O(n³)。
既定の自動選択でこの計算を使うのは n < 100 かつ同値なしの場合に限る。

D ≥ 1/2 の場合は両方向の事象の重なりの確率が 0 になるため、
[片側の上側確率](https://docs.scipy.org/doc/scipy/reference/generated/scipy.special.smirnov.html)の
2 倍を使う。D の補数を元の観測の小さい側の確率から直接求める。
[極限分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.kstwobign.html)は
引数 0.82 で二つの級数を切り替える。

## 核と検査

- [StatisticsGoodness.lean](../../lean/Yulang/StatisticsGoodness.lean) の
  `jump`・`band`・`lowerLimit` は整数尺度上の段差内の上下界と両側不等式、
  `countCut` は接頭部という仮定からの個数の制約、`conserve` は各段での保存を
  仮定したときに失った重みの総和と最終の重みの和が初期値に等しいこと。
  `reflected`・`midpoint` は確率点の対称性と段差の中点の恒等式。
  `lake build --wfail Yulang.StatisticsGoodness` と個別の `lake env lean --trust=0` で
  7 件の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  確率分布の導出、数値誤差、実行系との対応は対象外。
- `cargo test --locked -p yu-core --features syntax --test script_stats gof:: -- --test-threads=2` は 5 件。
  自作 `ContinuousLaw`、手計算できる n = 2、同値、無限大の統計量、標準正規の 10 における
  1 標本の上側確率、整合しない確率の拒否を含む。
- [外部比較](../../tools/stats/check_gof.py)の `empirical` は R を有効にして 281 件。
  正規、t、ロジスティックの 3 分布で 14 組の入力を用意し、SciPy・NumPy・R と照合した。
  `ks_grid` は [有限標本](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.kstwo.html)
  51 件と極限分布 14 件を絶対許容差 0、相対許容差 2×10⁻¹⁰ で検査した。
  追加の既定メソッドは 6 個。ガイド 2 例と実行ファイルも検査した。
