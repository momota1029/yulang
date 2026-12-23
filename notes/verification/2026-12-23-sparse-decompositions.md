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
