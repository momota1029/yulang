# 正規分位点の評価（2026-12-22）

[Q–Q 図](../../examples/stats/gof.md)では標本の長さだけ `qnorm` を使う。
従来は 1 点につき二分探索の各段で不完全ガンマ関数を評価した。
今回の [standard_score](../../lib/std/stats/special.yu) は中心で次数 15、
裾では次数 23 または 27 の多項式を使う。裾では対数と平方根を 1 回ずつ使う。
既存の引数の検査と標準化、t 分布などの分位点の探索は変えていない。
演算の回数から評価法を選び、速度比は測定していない。

## 係数の生成と核の範囲

- 標準正規の分位点を Q とする。|p−1/2| ≤ 1/4 は対称性を使い
  Q(p)/(p−1/2) を 32(p−1/2)²−1 の関数として近似する。
  [逆誤差関数](https://dlmf.nist.gov/7.17)と Q の関係を使用した。
- 裾では t = √(−log(min(p,1−p)))、r = 1/t と置く。|Q(p)|/t を
  r の区間 [1/32,1/8]、[1/8,3/8]、[3/8,7/8] ごとに近似し、最後に倍率と符号を戻す。
  最小の正の binary64 を含む範囲。`log(erfc(y))` の方程式を高精度で解き、
  [Chebyshev 補間](https://mpmath.org/doc/current/calculus/approximation.html)により係数を得る。
  係数はこのために計算したもの。mpmath 1.4.1 は開発時の再生成だけで使う。
- `python -B tools/stats/normal_coefficients.py --check` で 65 桁の作業精度から
  係数を再生成し、Yulang ソースと一致した。
- [StatisticsQuantile.lean](../../lean/Yulang/StatisticsQuantile.lean) の `polynomialValue` は
  最高次からの Horner 法と次数を明示した和との一致、`symmetry` は中心部の反対称性、
  `rescale` は裾の倍率の復元を扱う。`lake build --wfail Yulang.StatisticsQuantile` と
  個別の `lake env lean --trust=0` による依存は `propext`、`Classical.choice`、
  `Quot.sound` の範囲内。補間誤差、丸め、実行系との対応は証明の対象外。

## 数値検査

- `cargo test --locked -p yu-core --features syntax --test script_stats laws:: -- --test-threads=2`
  は 6 件、同様に `rare_events_do_not` は 1 件、`gof::` は 5 件通過。
- [normal_grid](../../tools/stats/check_distributions.py) は中央、分割点周辺の隣接値、
  正の最小値、1 未満の最大値を含む。シード 199、1,447 個の異なる入力に対し、
  [SciPy ndtri](https://docs.scipy.org/doc/scipy/reference/generated/scipy.special.ndtri.html)
  との最大絶対差は 1.43×10⁻¹⁴ 未満、0 を除く最大相対差は 8.24×10⁻¹⁶ 未満。
  順序の逆転はこの集合で 0 件。端点を共有する 7 組で参照値と順序をそれぞれ比較した。
  全入力での単調性や正しい丸めを保証する結果ではない。
- R を有効にして `empirical` と `distributions` を計 471 件再検査した。
