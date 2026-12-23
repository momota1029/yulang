# 行・列の集計と重み

## 核での扱い

[配列と列](../../spec/04b-arrays.md)の添字、既存の整数、比較、関数適用、
安定な並べ替え、畳み込みを使う。言語の構文やホスト操作は追加しない。
[BiocSummaries](../../lean/Yulang/BiocSummaries.lean) は検査済みの有限な列を扱う。

- `one_pass`、`stored_moments` は重み `w` と測定値 `x` の組から
  `Σwx` と `Σwx²` を一度で集め、`wx = 0` の組を省略できることを表す。
  `W = Σw` と `Σw²` は値がゼロの位置も含めて別に求める。
  分子 `W Σwx² − (Σwx)²` の中心化、相対重み、反復回数の分母は
  [StatisticsWeights](../../lean/Yulang/StatisticsWeights.lean) の
  `centered`、`offDiagonal`、`grid`、`frequency` に従う。
- `missing_mass` は対象外の重みの合計を差で表す。
  `gap_after_prefix` は、正の重みを持つ位置とその部分列が同じ接頭部を持ち、
  その直後が異なるという条件のもとで、最初の違いを取り出す。逆順でも使える。
- 重みの中心位置を 2 倍し、通過済みの重みが `a` なら次を `2a + w` とする。
  `center_gap`、`run_bounds` は正の重みのときの中心位置の順序と区間の両端を扱う。
  `constant_segment` は同じ値の間を線形補間した分子、`shift_interpolation` は
  補間と拡大・平行移動の関係を扱う。同値の区間の外側から補間するときは
  **区間の最初と最後に来た重み**が必要。
- 整数の重みを繰り返しとみなす場合は各区間の端の重みを 1 とする。
  `repeated_interval` は繰り返しに含まれる中央位置の条件を示す。
  `half_mass` は中央がちょうど境界にあるときの分子が両端の値の和になることを示す。
- `virtual_order` は値の並びの途中に同じ値が並ぶ場合の添字を扱う。
  `any_hit` と `all_hit` は個数による判定、`picks` は各位置で指定した相手軸の添字を読む式を扱う。

`lake build --wfail Yulang.BiocSummaries` と `lake env lean --trust=0` で
[監査対象](../../lean/Audit.lean)の 14 件を確認した。依存公理の和集合は
`propext`、`Classical.choice`、`Quot.sound`。
個々の等式と前提を対象とし、整列・探索の実装、binary64 への変換と丸め、
外部パッケージとの一致、Yulang の実行全体はこれらの主張に含めない。

## 補間と分母を選ぶ

[ベクトル](../../examples/stats/covariance.md)では `weighted_median` と `weighted_mad` に
`interpolate=false` を指定できる。重みの合計の半分で区間が分かれるときに限り、
前後の平均を返す。反復回数は非負の整数として扱い、この規則と同じ境界を使う。

[行・列の集計](../../examples/bioc/summaries.md)では保存形式を切り替えても規則をそろえる。
重みを各位置で binary64 の単位 `2⁻¹⁰⁷⁴` の整数倍にし、反復回数は整数のまま保持する。
正の重みの位置と分母を軸間で共有する。中央値が決まった後の絶対偏差は
その中央値を binary64 に丸めた値からの距離として計算する。
行・列の MAD には `1.4826` を掛ける。ベクトルでは倍率を掛けない。

`x = (0,0,10)`、`w = (1,2,5)` では、補間する中央値が `40/7`、反復回数の中央値が `10`。
R 4.5.3 で各行が `x` の表を調べたところ、MatrixGenerics 1.22.0 の
`rowWeightedMedians` は通常の行列と DelayedArray では前者、`dgCMatrix` と
sparseMatrixStats 1.22.0 では後者になった。R との比較ではそれぞれに対応する関数を選んだ。

同値の順序にも注意が要る。次の例は補間の際の違いを分離する。

```r
x <- c(0,0,10)
w <- c(1,2,5)
d <- abs(x - matrixStats::weightedMedian(x,w))
matrixStats::weightedMedian(d,w)
i <- order(d, method="radix")
matrixStats::weightedMedian(d[i],w[i])
```

matrixStats 1.6.0 の結果は約 4.897959、5 の順。
Yulang は同値について入力順を保ち、どちらも 5 になる。
[weightedMedian の補間](https://search.r-project.org/CRAN/refmans/matrixStats/html/weightedMedian.html)
に合わせた計算だが、同値の内部順による差があり、全入力の一致は主張しない。

[`weightedVar`](https://search.r-project.org/CRAN/refmans/matrixStats/html/weightedVar.html)
との照合では正の整数の重みを使った。反復回数は分母が `W − 1`。
相対重みの補正は `W − Σwᵢ²/W`、母分散は `W` とする。
負の重みと非有限値は拒否する。

## 累積値・差分・選択の核

[BiocSeries](../../lean/Yulang/BiocSeries.lean) も通常の関数、添字、畳み込みで表す。

- `scan_length`、`scan_at` は状態の更新ごとに値を 1 個取り出すと、
  長さは入力と等しく、位置 `i` が先頭 `i+1` 個を畳み込んだ状態に対応することを扱う。
  `scan_fill` はこの列を長さの等しいバッファへ順に書いた結果を示す。
- `lag_bounds`、`lag_target` は幅 `k` で差を取れる範囲と、後ろの項の位置から新しい位置への写像。
  `outside`、`combine`、`columns` は元の列の非ゼロ位置とそれをずらした位置から
  差を作る式と行・列の向きの対応を扱う。`difference_order`、`second_difference` は
  差分を繰り返したときの合成と 2 階差分の式を扱う。
- `rescale_square` と `carried_product` は倍率を分けたときの平方と積。
  `select_groups` は指定順に選んでからの集計、`table_zeros` は同じ値を補うときの個数。
  後者は反復列を末尾に連結した場合についての等式。

`lake build --wfail Yulang.BiocSeries` と `lake env lean --trust=0` で
[監査対象](../../lean/Audit.lean)の 14 件を確認した。依存公理の和集合は
`propext`、`Classical.choice`、`Quot.sound`。有限精度の誤差、圧縮列の併合ループ、
Rust と Yulang の実行に関する主張は含めない。

### 累積関数のコピー

[`series.yu`](../../lib/std/stats/series.yu) の累積関数は `prefix_values` 内の配列へ
先頭から順に書く。移動和も有効な窓の数だけ配列を用意し、窓から出る値を引き、
新しい値を足す。途中で有限でない和が生じたときの再計算は保持する。

[疎行列と同じリスト連結のカウンタ](2026-12-23-bioc-exchange.md#リスト連結時のコピー)で、
長さ 256 の `1.0` の列に対して関数を一つずつ実行した。変更前は `08c2abdbd0`。
`cumsum`、`cumprod`、`cummin`、`cummax` と `ewma 0.2` はそれぞれ 32,650 要素、
`rolling_sum 3` と `rolling_mean 3` はそれぞれ 32,141 要素。配列への変更後は各 10 要素。
[回帰検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)は関数をまとめ、
結果とリストのコピー数の上限を検査する。配列の複製、総メモリや時間の比較は含まない。

## 仮想的に長い軸の分位点

`d95e2bdf1a` では次の出力が `[[3.0, 7.0]]` になった。
行位置を整数で保持しても、type 7 の位置 `(n−1)p` の乗算時に
`n−1 = 2^53+1` が binary64 で `2^53` に丸められたためである。

```yulang
use std::bioc::sparse::*
my n = 9007199254740994
my a = sparse_matrix n 1 [0,1,n-1] [0,0,0] [3.0,5.0,7.0]
say: a.col_quantiles [0.9999999999999999,1.0]
```

ここで `p = 1−2^-53` なら正確な位置は `2^53−2^-53`。3 と 5 の間で
5 に極めて近い位置となり、binary64 の結果は `[[5.0, 7.0]]` となる。
[順序統計](../../lib/std/stats/order.yu)では `n > 2^53` で
[共通の整数換算](../../lib/std/stats/numeric.yu)により `p = P/D`、`D = 2^1074` とおく。
`(n−1)P` を `D` で割った商と余りを求め、補間する 2 値も同じ単位に換算する。
補間してから `float` に一度だけ丸める。`n ≤ 2^53` では従来の binary64 の位置計算を使う。

[BiocSummaries](../../lean/Yulang/BiocSummaries.lean) に追加した `type7_bounds` は
分母が正、分子が 0 以上分母以下のときの商と余りの範囲、商と余りからの復元、
余りが 0 でないときの右端の添字を扱う。`type7_blend` は整数上の補間式の対応。
`lake build --wfail Yulang.BiocSummaries` と `lake env lean --trust=0` で検査した。
前者は `propext` と `Quot.sound`、後者はさらに `Classical.choice` に依存する。
これらは整数計算の性質であり、整数への換算と丸めについては
[Python の Fraction との比較](../../tools/bioc/compare_summaries.py)で調べた。
長さが `2^53+4` から `2^1074+1` までの 6 列と、各列で 2 個の欠損を取り除いた場合の
両端に近い分位点など、168 個が最終的な binary64 の値まで一致した。

## 行・列での照合

[重みの検査](../../tools/bioc/compare_summaries.py)は同じ入力を横と縦でそれぞれ
配列、遅延行列、圧縮列に渡し、当初は 5 組の入力と 10 種の集計で計 5,160 個の値を照合した。
[平均を加えた再検査](2026-12-23-bioc-library.md#重み付き平均の再現と修正後の照合)は同じ 5 組で 5,676 個。
同値の順序、途中のゼロ、近接する値、`5e-324` から `1e300` までの重み、
`2^53` を超える反復回数を含む。分散は Python の `Fraction`、標準偏差は高精度の平方根、
中央値と MAD は各位置の重みか反復回数から計算した。合計回数が 1,000 未満なら
実際に展開した列の標本分散とも比較した。参照値の `math.ulp` を単位として、
標準偏差は 4、ほかは 1 以内だった。

[累積値・差分などの検査](../../tools/bioc/compare_series.py)では
[R で生成した](../../tools/bioc/reference_series.R) 7×9、8×5、4×4 の整数の表を
`matrix`、`DelayedMatrix`、`dgCMatrix` として調べた。
行・列の累積和、累積積、累積最小値・最大値、積、指定値の度数、グループごとの平均、
幅 1・2 の差、および隣接差分を 0・1・2 回取った後のばらつきについて
MatrixGenerics 1.22.0 と 390 結果が一致した。グループの平均には
`FUN=rowMeans2` または `FUN=colMeans2` を指定した。
比較は[共通の条件](../../tools/bioc/compare.py)で、数値の許容誤差は絶対 2e-12 または相対 2e-10。

`sparse_row_diffs` と `sparse_col_diffs` では 0 行や 0 列、軸長以上の幅、
差がゼロになる位置も含む 8 形状、計 66 結果を別に検査した。
Python で小さな整数の表から直接引き算し、寸法、格納数、列ポインタ、行番号、値まで一致。
[回帰検査](../../crates/yu-core/tests/script_stats/bioc_series.rs)では、
途中の積や差が有限範囲を外れる入力、最小正数を含む別の行、
指定した列以外を読むと失敗する遅延行列なども検査した。

256 行 1 列に 256 から 1 までを順に格納した圧縮列 `m` に対し、
`say: (m.sparse_col_diffs 1).nnzero` は 255 を返す。
上のリスト連結のカウンタは結果を順に連結する試作時の 32,395 から、
配列を用意して書き込む `758de8ef71` では 10 になった。
試作はコミット前の比較である。現行の[コピー数の検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)は
昇順の列と対角行列で値と上限を検査する。

## 局所関数名と初期値を分けた再現例

`a3f6df9fe4` の release CLI で `YULANG_CACHE=off` とし、次の 2 本を個別に実行した。

```yulang
my reduce m =
    my next xs _ = xs
    my summarize xs = (0..<1).fold xs next
    m.map summarize
say: reduce [1]
```

```yulang
my reduce m =
    my next xs = xs
    my summarize xs = next xs
    m.map summarize
say: reduce [1]
```

両方とも `m.map summarize` の `summarize` で `InconsistentTypes`
（上は `89..98`、下は `74..83`）。それぞれ 2 か所の `next` を `step` にすると `[1]` になった。
下で `summarize` の定義を除き `m.map next` と直接渡す場合も `[1]`。
[制御構文](../../spec/03c-control.md)にも `next` が現れるが、ここで観測した名前による差の
原因や、本来どの名前をどう解決すべきかは確定していない。

これとは別に、[初期値の比較例](2026-12-23-streaming-bioc.md#初期値の型を決める位置)
も同じ版で再実行した。空リストと組は型注釈なしで `[x]` と `(true, 1)` を返した。
`just 1` では `Unsupported(MlArgument)`、初期値とコールバックに `opt int` を明記した
`[].fold x hold` でも同じ診断。`hold` と同じ型の関数を直接呼ぶと `just 1` を返した。

## 状態の受け渡しと出力先

[map の順序](../../spec/03c-control.md)と配列の更新を使う。
[BiocSeries](../../lean/Yulang/BiocSeries.lean) の `emitSteps` は、1 回の更新ごとに次の状態と
出力を 1 個ずつ受け取る。更新の内部で必要な乱数の個数は一定と仮定しない。

- `emit_order` は、状態とこれまでの出力列を一緒に畳み込む場合との最終状態・出力順の一致。
- `emit_blocks` は、途中で分割して第 1 部の最終状態を第 2 部に渡した場合の同じ一致。
- `emit_position` は、入力と同じ長さのバッファへ順に出力した結果。
- `paired_positions` は、一つの添字列を二つの測定列に使ったときの位置の対応。

[整数区間](../../lean/Yulang/BiocIntervals.lean) の `run_capacity` は、長さが 0 の記録を飛ばし、
最後の値と同じ値をまとめるとき、直前の値と個数だけから計算した必要な格納数と、
実際の格納内容の長さが一致することを示す。`run_decode` は展開後の列の一致、
`run_end` は最後の区間を追加した後の排他的な終了位置を扱う。

`lake build --wfail Yulang.BiocSeries Yulang.BiocIntervals` と `lake env lean --trust=0` で
[7 件を監査](../../lean/Audit.lean)した。`run_end` が `propext` と `Quot.sound`、
残り 6 件は `propext` に依存する。乱数生成器の分布、更新の内部の計算、
レジスタ実行時の最適化、近似誤差の性質は主張に含めない。

## 小さい標本の非復元抽出

[StatisticsResampling](../../lean/Yulang/StatisticsResampling.lean) の `PartialShuffle` は
残りの個数を `n`、選択位置を `j` として、`j` の値を読み、そこへ `n-1` の値を置いた後、
有効範囲を 1 縮める。全位置を初期化する方法を位置から値への関数で表し、変更履歴を持つ方法は
ある位置への最後の代入を読み、代入がなければ位置自体を返す。

- `same_picks` は、同じ初期状態と同じ位置の列に対する出力の一致と、履歴に追加する件数が
  抽出数に等しいことを示す。同じ位置を上書きする表なら必要なキーはこれ以下になる。
- `distinct` は、有効範囲の値が互いに異なり、毎回その範囲から位置を選ぶときの重複の排除。
- `without_replacement` は、初期履歴を空とした場合の同じ性質。

`lake build --wfail Yulang.StatisticsResampling` と `lake env lean --trust=0` で
[3 件を監査](../../lean/Audit.lean)した。依存する公理は `propext` と `Quot.sound`。
表の衝突処理、乱数から位置を決める処理や確率分布はこの主張に含めない。
実装では検査済みの整数、配列、局所状態と既存の `draw_sequence` だけを使う。

## 行列の重み付き平均を一度だけ丸める

`f23d0506e0` の数値照合に平均を加えたところ、`gaps` の第 3 行で
密行列と分数の参照値の差が 11 ULP になった。次の短い入力でも差を再現できる。

```yulang
use std::bioc::matrix::*
use std::bioc::sparse::*
use std::bioc::delayed::*
use std::bioc::missing::*
my a = [[1.0,-5.0]]
my w = [1.0,2.0]
say: a.row_weighted_means w
say: (delayed_rows a).row_weighted_means w
say: (sparsify a).row_weighted_means w
say: (a.with_missing [] []).row_observed_weighted_means w
```

正確な値は (1 − 10) / 3 = −3。先頭 2 件で 1/3 と 2/3 を先に丸めると
約 −2.9999999999999996 になる。後の 2 件では −3 になる。
[StatisticsWeights.location](../../lean/Yulang/StatisticsWeights.lean) は
重みを共通に `q` 倍、値を共通に `u` 倍してから加算した分子と元の平均の関係を表す。
[BiocSummaries.one_pass](../../lean/Yulang/BiocSummaries.lean) の第 1 成分と
`stored_moments` に従い、行列では圧縮列で既に使っていた整数の積和を共有し、最後に比を求める。
観測済みの位置は重みが 0 でも有限性を検査する。欠損位置は読まない。
整数から binary64 への丸めはこれらの Lean の命題には含まない。
