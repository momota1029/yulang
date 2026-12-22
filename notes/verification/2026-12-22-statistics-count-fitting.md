# 回数とカテゴリの推定（2026-12-22）

[使い方](../../examples/stats/fitting.md) と [実装](../../lib/std/stats/count_fitting.yu)。
[ポアソン](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Poisson.html)、
[幾何](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Geometric.html)、
[二項](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/Binomial.html)、
[負の二項](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/NegBinomial.html)の
パラメータは R に合わせた。幾何と負の二項では失敗回数を数える。
`fit_bernoulli` は個別の成否、`fit_binomial` は固定試行数ごとの成功回数を対象にする。
`fit_categorical` の水準は観測した文字列の初出順で、最後の確率は他の確率から決まる。

## 分散が平均に近い標本

負の二項分布の標本平均を m、形状を r とする。成功確率を r/(r+m) と置き、
Σ(ψ(r+xᵢ) − ψ(r)) − n log(1+m/r) が 0 となる正の r を探す。
[有限解の条件](https://projecteuclid.org/journals/electronic-journal-of-statistics/volume-7/issue-none/On-the-existence-of-maximum-likelihood-estimators-in-Poisson-gamma/10.1214/13-EJS852.pdf#page=7)に対応する
n(Σxᵢ² − Σxᵢ) − (Σxᵢ)² の符号は、[任意精度整数](../../spec/04-types.md)で調べる。
正ならモーメント推定値から上限と下限を挟み、二分法を使う。

- `psi_gap` の差を大きい r で求めるときは、逆数の二乗に関する多項式の差商を使う。
- r ≥ 12 かつ r ≥ 8 max(xᵢ) では、スコアを 2(r+m)² 倍する。
  定数項 Σ(xᵢ − (xᵢ−m)²) は先に求めた整数を使う。残りは
  (r+m)² − r(r+xᵢ) = r(2m−xᵢ) + m² と、(xᵢ−m)/(r+m) に関する対数の展開を使う。
  例えば `[999998999999,1000000999999]` は分母 n の分散が平均より 1 大きい。
  直接の差で約 1.00007214×10²⁴ となった形状を、約 9.99999999997333×10²³ に修正できた。

## 確率質量と尤度

`dbinom 1000000000000 0.5 500000000000` は、巨大な対数二項係数と
確率の対数が相殺して約 7.97918188×10⁻⁷ になっていた。
[`counts.yu`](../../lib/std/stats/counts.yu) で `gamma_scale` を使い、ガンマ関数の対数と
主要項の差を先に取る。推定時と確率質量の計算で同じ関数を使う。修正後は
約 7.97884560802668×10⁻⁷ で、R と 80 桁の直接計算との相対差は 3×10⁻¹⁵ 未満。
試行数 0 の二項分布は点質量として扱い、0 除算を避ける。
成功確率が 1 に丸められる場合に備え、推定した分布は失敗確率を別に保持する。

## 検査と範囲

- [`check_count_fitting.py`](../../tools/stats/check_count_fitting.py) を
  [統合検査](2026-12-22-statistics-integration.md)の `compare.py` から呼ぶ。
  SciPy のスコア・分布との照合 156 件、
  [`MASS::fitdistr`](https://stat.ethz.ch/R-manual/R-devel/library/MASS/html/fitdistr.html)と
  R の確率質量 16 件（`--r-packages`）、mpmath 100 桁の直接計算 16 件（`--mpmath`）が通過。
  負の二項の R との相対許容差は 2×10⁻⁷。多倍長の負の二項は相対 2×10⁻¹¹、絶対 0。
  `check_methods.py` では新しい 6 メソッドが対応する関数の出力と一致した。
- `cargo test --locked -p yu-core --features syntax --test script_stats count_fitting:: -- --test-threads=2`
  はデバッグ情報ありと `CARGO_PROFILE_DEV_DEBUG=0` の両方で 6 件通過。
  ゼロ件、カテゴリの順序、固定試行数と個別の成否、分散の境界、極端な件数などを確認した。
- `lean/` で `lake build --wfail Yulang.StatisticsCountFitting` が通過。
  [`StatisticsCountFitting.lean`](../../lean/Yulang/StatisticsCountFitting.lean) の 9 件は
  `lake env lean --trust=0` による `#print axioms` で `propext`、`Classical.choice`、
  `Quot.sound` の範囲に収まった。スコアの代数、分散の分子、正規化や差商の恒等式が対象。
  解の存在・一意性、浮動小数点の誤差や反復回数の十分性までは扱わない。
