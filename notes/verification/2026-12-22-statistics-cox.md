# 正定値行列の分解と Cox 回帰（2026-12-22）

[ガイドと例](../../examples/stats/cox.md)を参照。対称正定値行列を相関行列の尺度で
[Cholesky 分解](https://numpy.org/doc/stable/reference/generated/numpy.linalg.cholesky.html)
し、元の単位に戻す。連立方程式には前進・後退代入を使う。
[マハラノビス距離](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/mahalanobis.html)
にはその二乗を返す R の規約を用いた。

[Cox モデル](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/coxph.html)
では列を中心化して尺度をそろえ、時刻の降順でリスク集合の 0、1、2 次の重み付き和を更新する。
線形予測子の最大値が変わるたびに、既存の和の尺度を変更する。同時刻のイベント分を
別に保持して Efron 法と Breslow 法の正の重みを使い分けた。
係数は部分対数尤度を使った Newton 法とステップ幅の縮小で求める。
短縮前の線形予測子の変化の最大絶対値 1e-8 未満を収束条件とした。
[生存曲線](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/survfit.coxph.html)
は全列の訓練平均を基準とする。情報行列が特異な場合の推定、左切断、時間依存の共変量、
層別の基準ハザード、比例ハザード性の検定は含まない。

## 核の範囲

[StatisticsCox.lean](../../lean/Yulang/StatisticsCox.lean) の `solve` と `quadratic` は
分解と代入の等式を仮定した解と二次形式、`efron` と `first` はイベントの寄与と第 1 項の一致、
`rescale` は重みと分母の定数倍、`centered` は中心化の恒等式、`baseline` は相対リスクと
基準値の係数の相殺を扱う。`lake build --wfail Yulang.StatisticsCox` と個別の
`lake env lean --trust=0` で監査した。7 件の依存の和集合は `propext`、`Classical.choice`、
`Quot.sound`。行列分解の存在、反復の収束や漸近理論、数値誤差・実行系との対応は対象外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats cox:: -- --test-threads=2`
  の 5 件。手計算できる同順位の例、2 方式が一致する無同順位の例、未収束、特異な行列を含む。
  係数列と曲線の一致は全要素を含む実行結果を Rust 側で比較した。
- [外部比較](../../tools/stats/check_cox.py)は 231 件。NumPy・SciPy と行列計算を 42 件、
  [statsmodels PHReg](https://www.statsmodels.org/stable/generated/statsmodels.duration.hazard_regression.PHReg.html)
  と係数、線形予測子、共分散、検定、対比等を 126 件、R の `survival` と 54 件比較。
  さらに R 同梱の [lung](https://stat.ethz.ch/R-manual/R-devel/library/survival/html/lung.html)
  の 228 行で 9 件を比較した。R の `nocenter=NULL` を指定し、2 値の列を含め全列を中心化した。
  R モデルとの比較許容差は相対 1e-8、絶対 1e-10。
- ガイド 2 例と実行ファイル、追加メソッド 13 個を検査した。
