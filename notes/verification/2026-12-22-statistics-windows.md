# 移動統計と指数平滑の検査（2026-12-22）

[利用例](../../examples/stats/windows.md) を参照。`moving_window` は窓幅と入力を持つ。
各種の移動統計は完全な窓だけを返す。`Forecaster` では 1 期先を 1 とする。
時系列の間隔や欠損の扱いは呼び出し側でそろえる。

## 核の範囲

[StatisticsWindows.lean](../../lean/Yulang/StatisticsWindows.lean) では、`split` が
隣接ブロックから窓を復元するリストの等式、`select` が左右のリストから指定順位を取り出す
規則を扱う。`shiftedProduct`、`mergeCorrection`、`weightedDenominator`、`scales` は
積の平行移動、2 区間をまとめる補正、指数重みの分母、尺度の変更の代数部分。
`rotate` は季節の添字の更新、`evenTrend` は偶数幅の中央化、`additive` は加法の
Holt-Winters 更新のうち水準と季節項の式を扱う。
`lake build --wfail Yulang.StatisticsWindows` と `lake env lean --trust=0` で
9 件の公理依存を監査した。和集合は `propext`、`Classical.choice`、`Quot.sound`。
木の全更新の正しさ、丸め誤差の上界、モデル選択や予測精度、ソースとの対応は範囲外。

## 検査

- `cargo test --locked -p yu-core --features syntax --test script_stats windows -- --test-threads=2`
  が 5 件通過。大きな外れ値が窓から外れた後、合計のオーバーフローからの回復、同値、
  短い系列、分散の補正、位相の更新、自作予測器と不正な入力を含む。
- [参照値照合](../../tools/stats/check_windows.py) の `windows` と `scales` は 111 件。
  [pandas の移動統計](https://pandas.pydata.org/docs/reference/api/pandas.DataFrame.rolling.html)
  と [指数加重](https://pandas.pydata.org/docs/reference/api/pandas.Series.ewm.html)、
  NumPy の個別窓による計算と比較した。尺度差の検査では絶対誤差許容値を 0 とした。
  `smoothing` は R の [decompose](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/decompose.html)、
  [HoltWinters](https://stat.ethz.ch/R-manual/R-devel/library/stats/html/HoltWinters.html) で
  128 件を比較した。周期 3、4、7、12、係数は指定値、途中からの更新も含む。
- 既存の `check_models.time_series` は R と statsmodels を含め 20 件通過。
  追加した既定メソッドの 26 件と、ガイドの公開値 437、型・role 33、実行例 30 件を検査した。
- 移動標準偏差では 2 ブロックの区間集計、中央値では順位木を用いる。
  窓幅ごとの実行時間の比較は行っていない。移動和の途中で非有限値が出たときは
  窓ごとに値を集めて計算し直すため、その場合の計算量は窓幅にも比例する。
