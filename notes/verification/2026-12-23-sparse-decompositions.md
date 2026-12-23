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
