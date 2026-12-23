# 疎行列からの分解と射影

## 空の行と列を除くときの条件

[逐次 QR 分解](../../spec/04b-arrays.md#4b3-逐次-qr-分解確定2026-12-20)に渡す前に、
列の中心と尺度を元の全観測から決める。非ゼロ要素のない行を数え、その個数を `n` とする。
変換後にこの各行の値が `b` になるとき、`n` 行を `√n b` の 1 行に置換できる。
この行がゼロのときは省ける。空の列の中心はゼロで、尺度の調整を求めると定数列として拒否する。

[BiocSparse](../../lean/Yulang/BiocSparse.lean) では、
`gram_permutation` と `gram_repeat` で行の並べ替えと、繰り返す行の寄与を表す。
`gram_collapse` は、同じ行が `n` 本あるという並べ替えの条件と `w*w = n` を仮定し、
置換後にも列間の各内積が変わらないことを示す。
`expand_repeat` は `w*u = a` と `w*v = b` のときに `n*u*v = a*b` となることを扱う。
この等式は左特異ベクトルの集約された座標を元の位置へ均等に配るときに使う。
行列の読み出しや浮動小数点演算の誤差、分解全体の正しさはこれらの主張に含まない。

### 再現例

```yulang
use std::bioc::sparse::*
use std::bioc::singular::*
my m = sparse_matrix 9007199254741001 3 [1,9007199254741000] [2,1] [3.0,4.0]
say m.singular_values
```

実行結果は `[4.0, 3.0, 0.0]`。元の行数に比例する配列を確保できない例で、
行位置の集合、列ごとの集計、縮小後の QR を通る。実行時間の優劣を示す試験ではない。
隣接する大きな行番号の[テスト](../../crates/yu-core/tests/script_stats/bioc_compact.rs)では、
重複を整数座標のまま集計すると残る列は 1、3、4、小さい方の行番号の値は列 4 にある。

### この段階の照合

- `cargo test --locked -p yu-core --features syntax --test script_stats -- bioc_compact::` で 5 件。
  元の軸の順序、中心化後の復元、特異値ゼロを含む直交性、極端な桁、定数列の拒否を調べた。
- `python3 tools/bioc/compare_sources.py "$cli"` で BiocSingular 1.26.1、
  DelayedArray 0.36.1、ScaledMatrix 1.18.0 と SVD 23 ケース、PCA 21 ケースを照合した。
  [追加した入力](../../tools/bioc/reference_sources.R)に空行・空列、同一の観測、転置を含めた。
  特異値だけの結果と学習に含めなかった観測の予測も比較した。
- `python3 tools/bioc/check_guide.py "$cli"` で公開名と実行例を含む 31 本が通った。
- `lake build --wfail Yulang.BiocSparse` と `lake env lean --trust=0 --stdin` で
  上記 4 定理の `#print axioms` はいずれも `propext, Classical.choice, Quot.sound`。

## 変換を含む行列とベクトルの積

列ごとの変換を `f_j` とし、`Z[i,j] = f_j(X[i,j])` とする。
未格納の位置がある列では `b[j] = f_j(0)`、ない列では `b[j] = 0` と置く。
各行の `Zv` は共通の `Σ b[j]v[j]` に、格納された位置だけ
`Z[i,j]v[j] − b[j]v[j]` を加えたものになる。
`Zᵀw` の第 j 成分は、未格納の位置の重みの和に `b[j]` を掛け、
格納された位置の `Z[i,j]w[i]` を足す。未格納分の重みは全体の和から格納分を引く。
予測時の桁落ちを抑えるため、格納分は元の値から変換し、ゼロの変換との差を格納しない。

`BiocSparse.affine_dot` は各座標を「重み、基準値、格納された値の有無と値」で表し、
この加減算が展開した内積に等しいことを可換環上で示す。`repeated_baseline` は基準値が
一定のときの積のくくり出しを扱う。両方とも単体の公理監査で
`propext, Classical.choice, Quot.sound`。数値誤差や CSC と座標列の変換は対象外。

[積と射影の回帰試験](../../crates/yu-core/tests/script_stats/bioc_products.rs) 6 件で
空の軸、入力の不変性、寸法の事前検査、列の順序、`1e16` 付近の差と、共通部分だけが
オーバーフローする `1e308` の例を検査した。上記 `compare_sources.py` に R の
`%*%` と `crossprod` との照合を加えた。学習に使わない入力にも全ゼロの行と列を設け、
同じ SVD 23 件、PCA 21 件の範囲で各方向の積と疎行列の予測を追加照合した。

## 少数の成分を求める反復法

[BiocSingular の分解の選択肢](https://bioconductor.org/packages/release/bioc/vignettes/BiocSingular/inst/doc/decomposition.html)、
[Halko, Martinsson, Tropp の部分空間反復](https://arxiv.org/abs/0909.4061)を参照した。
ここでは列ごとに変換した行列を共通の最大絶対値で割って `Z` とし、右側の直交基底
`Q = orth(ZᵀΩ)` を生成する。正規乱数は `std::stats::sample` の系列を使う。
各反復で `orth(ZQ)`、その左から `Zᵀ` を掛けた結果の直交化を行う。
最後に `B = ZQ` の各列と単位行列を同じ回転で更新する。
`B = U D Vᵀ` に対して元の変数の負荷量は `Q V`、得点は `U D` に共通の倍率を戻す。

`BiocSparse.action_add` と `sketch_scores` は座標の有限なリストについて、
`Z(Qv) = (ZQ)v` の各行での等式を示す。`orthogonal_energy` は近似と残差の内積が
ゼロという条件下で、元の二乗和が近似と残差の二乗和の和になることを示す。
そこで分散の分母には、抽出した成分以外も含む `Z` 全体の二乗和を使う。
これら 3 定理の単体監査で現れた公理は `propext, Classical.choice, Quot.sound`。
直交性、近似誤差の確率的な上限、乱数の性質、実装との対応までは主張しない。

最後の `B` を [QR](../../spec/04b-arrays.md#4b3-逐次-qr-分解確定2026-12-20) で一度三角化し、
その小さい行列の Jacobi 回転を `B` と `Q` の両方に反映する。
`BiocSparse.gram_blocks` の仮定の下で保存されるのは列間の内積である。
`B` と `Q` の格納領域は探索幅に比例し、三角行列は探索幅の二乗になる。

### 反復法の再現と照合

`python3 -B tools/bioc/compare_randomized.py "$cli"` を NumPy 2.3.5 で実行した。
標準正規乱数の生成を Python で再現し、直交化は NumPy の QR、最後の回転は
LAPACK の SVD で独立に計算した。15 組で特異値、左右の直交性、部分空間を通じた復元、
特異値だけの結果、寄与率、学習時と学習外の得点、二乗和の分解を照合した。
`rtol=2e-9`、`atol=2e-10` はこの独立実装との照合に使う値で、近似自体の誤差の上限ではない。
以下は `||Z − Z_k||_F / ||Z||_F` の例。最適値は全 SVD の末尾の特異値から求めた。
各行で前処理、成分数、種などが異なる。行間で一つの設定の効果を測る表ではない。

| 入力 | 近似の相対残差 | 同じ成分数での最適値 |
| --- | ---: | ---: |
| `tall` | 0.746119 | 0.742873 |
| `raw`（余分な列と反復は 0） | 0.868067 | 0.748235 |
| `empty_rows` | 0.567772 | 0.559857 |
| `tied` | 0.333333 | 0.333333 |

[回帰試験](../../crates/yu-core/tests/script_stats/bioc_randomized.rs)は 6 件。桁の極端な入力、
必要な測定行列だけの読み出し、注釈と特徴量の絞り込み、事前の検査も含む。
下記の例では 4 個の格納値に対応する行と、中心化するときの集約行だけが
乱数生成の対象となる。中心化の有無にかかわらず、先頭 2 個は 8 と 6 に絶対誤差 `1e-7` 以内で一致した。

```yulang
use std::bioc::sparse::*
use std::bioc::randomized::*

my n = 9007199254741001
my m = sparse_matrix n 4 [1,9007199254741000,9007199254740999,25] [0,1,2,3] [8.0,6.0,5.0,1.0]
say: random_singular_values(oversample=1,iterations=3,seed=17,2,m)
say: random_singular_values(center=true,oversample=1,iterations=3,seed=17,2,m)
```

## 少数の成分を求めるときの時間

[比較用の入力と検査](../../tools/script-time/sparse_pca.py)は 144 行 48 列、格納値 192 個、
各列に 4 個、先頭 2 列の係数が大きい合成行列を使う。どちらも列を中心化し、先頭 2 成分の
得点と負荷量を含む結果を作る。この規模でも近似法を選ぶ理由があるかを調べた。
通常の `run_pca(rank=just 2,x)` は幅 48 の QR と Jacobi 回転を行う。
`run_random_pca(2,x)` は幅 7、反復 2 回、種 1。積と直交化を繰り返し、幅 7 の QR と
Jacobi 回転を使う。反復による読み出しと、回転の作業量の差を時間で比較する。

Linux x86_64、Core i7-12700 の論理 CPU 8、rustc 1.100.1、`dc208f519d` の計算部分。
[区間の定義](2026-12-23-bioc-phases.md)は両方とも同じ。`YULANG_CACHE=off`、
同一の release ビルドから作った実行用プログラムを 2 プロセス起動した。
各 1 回予熱後、近似先行、通常先行、近似先行で 3 組、計測用プロセスの経過時間は計 7.036 秒。
下表はミリ秒の中央値と最小〜最大。合計は各回の準備、コンパイル、VM 実行、終了処理を
合算してから中央値を取る。CLI の起動とファイルの読み込みは含めない。

```sh
cargo build --locked --release -p yu-core --features syntax,pdf --lib
python3 -B tools/script-time/sparse_pca.py "${CARGO_TARGET_DIR:-target}/release" --cpu 8
```

| 計算 | コンパイル | VM 実行 | 合計 |
| --- | ---: | ---: | ---: |
| 通常 | 94.038 (75.323〜94.166) | 1461.608 (1447.111〜1478.846) | 1541.817 (1537.637〜1573.668) |
| 近似 | 130.053 (123.644〜192.206) | 60.106 (59.043〜64.923) | 196.983 (185.780〜253.150) |

この入力では VM 実行時間の中央値の比は 24.32、合計は 7.83。通常法の寄与率は
42.687333905%、18.787450771%、近似法は 42.687333573%、18.787436735%。
全試行で、各寄与率が NumPy の通常の SVD と 0.0001 ポイント以内で一致することを検査した。
この誤差を許し、先頭に大きな成分があるこの例では近似法を選ぶ根拠になる。
異なる入力規模、特異値の分布、疎密、実行環境での速度や近似誤差はこの測定から分からない。

## 最後の割り算で有限になる列

`BiocSparse.scaled_difference` は、基準と平均の増分を引いて尺度で割る式で、
分子を共通の倍数にしたときの等式を、割り算を払った形で示す。
`scaled_restore` は逆変換、`scaled_energy` は列の二乗和に対する対応を与える。
二項の差は 1/2、三項の差と逆変換は 1/4 に縮めてから計算し、
二乗和の平方根や商、和の後で倍率を戻せる。通常の計算が有限なら縮めない。
これらは可換環での等式であり、binary64 の丸め、極小値の消失や、
そもそも表せない標準偏差・得点の回復は保証しない。
3 定理を `lake build --wfail Yulang.BiocSparse` と `lake env lean --trust=0 --stdin` で
検査した。依存公理は `propext, Classical.choice, Quot.sound`。
`bioc_products` の 8 件で、先頭だけが正の ±1.4e308 の 4 行の列、
同じ列に暗黙のゼロを加えた 5 行の列の標準化、得点の二乗和や復元を確認した。
