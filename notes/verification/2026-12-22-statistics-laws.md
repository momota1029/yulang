# 追加分布・切断・中央区間（2026-12-22）

[分布と引数](../../examples/stats/README.md) を参照。連続 7 分布、ベルヌーイ、
カテゴリ、ベータ二項を分布の値として追加した。カテゴリとベータ二項では両方向の
累積表を再利用する。位置・尺度変換と有限区間への切断は `continuous_law` を受け取る。
自作型は `continuous d.pdf d.cdf d.sf d.ppf` で変換できる。汎用 role の呼び出しを
同じ実装にネストしたときの `Unsupported(MlArgument)` を避け、束ねた関数を直接合成した。

## 核の範囲

[StatisticsLaws.lean](../../lean/Yulang/StatisticsLaws.lean) では `tails` と
`zeroWeight` が有限列を分けた質量の和とゼロの重みを扱う。`triangle` と
`triangleInverse` は三角分布で補数を使う計算の代数部分、`locationScale` は逆数を
仮定した位置と尺度の変換を扱う。`lake build --wfail Yulang.StatisticsLaws` と個別の
`lake env lean --trust=0` で監査済み。5 件の依存の和集合は `propext`、
`Classical.choice`、`Quot.sound`。各分布の正規化積分・二分探索の収束・浮動小数点の
誤差上界・Rust との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats laws:: -- --test-threads=2`
  で 5 件が通過した。自作の分布を束ねた変換と切断、上側の遠い区間、重みゼロ、
  最初に指定確率に達する添字、巨大な形状パラメータ、未定義の条件付けを含む。
- [追加照合](../../tools/stats/check_laws.py) 1,072 件と従来の `frozen_laws` 104 件を実行。
  例として SciPy の [三角分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.triang.html)、
  [対数ロジスティック分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.fisk.html)、
  [逆ガンマ分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.invgamma.html)、
  [ベータ二項分布](https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.betabinom.html)
  と比較した。大きな形状で `log_beta` の差が精度を失う場合は上昇階乗の式で計算し、
  Python の `Fraction` で 34 件を照合した。ガイドの公開値 487、型・role 33 と
  実行例 31 件が通過した。
- 区間の確率自体が 0 に丸まる切断や、分位点の引数が 0 や 1 に丸まるほど 1 に近い
  中央区間は扱えない。ベータ二項の確率表には試行数に比例する領域が必要。
