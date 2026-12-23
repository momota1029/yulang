# 数値行列の欠損位置を明示する

## 核での扱い

[列と配列](../../spec/04b-arrays.md)と[標準ライブラリの境界](../../spec/08-errors-std.md)を参照。
[BiocMissing](../../lean/Yulang/BiocMissing.lean) は、指定した添字列について読んではいけない位置を
真偽値の関数で表す。読み手は値を返す関数として扱う。欠損位置に特定の浮動小数点値や文字列を割り当てない。
構文、型規則、実行時の値の種類は従来のものを使う。

- `visible` はマスクが偽の位置を元の順に選んでから値を読む式との対応、
  `length_split` は観測数と欠損数の和、`complete` は欠損の有無と観測数の関係を表す。
- `ignored` では、指定範囲内の観測位置で一致する読み手からは同じ観測列を得る。
  `observed_fill` と `fill_at` は補った値が観測列を変えないことと、欠損位置で返す値を扱う。
  `fold_observed` は観測列の畳み込みと、欠損位置で状態を変えずに進む畳み込みの一致を示す。
- `selected` は添字の付け替えをマスクと測定値の両方に適用する式。
  `transposed` は位置を転置したときの所属関係を扱う。
  `duplicate` と `union` は欠損位置を重ねて指定したときの関係を扱う。

`lake build --wfail Yulang.BiocMissing` と `lake env lean --trust=0` で
[監査対象](../../lean/Audit.lean)の 11 件を検査した。依存公理の和集合は `propext` と `Quot.sound`。
これらは純粋な列、座標と関数に関する命題である。圧縮列の構築や調査、読取りの効果と回数、
浮動小数点計算、Rust と Yulang の実行が式に従うことは対象に含めていない。

## 読み出しと照合

[使い方](../../examples/bioc/missing.md)の `with_presence` は
[統計表](../../lib/std/stats/table.yu)の `present` と同じく、`true` を観測済みとする。
欠損のある位置だけを列ごとに圧縮する。`with_missing` は対になった行・列番号の集合、
`with_missing_pattern` は圧縮列の非ゼロ位置を使う。両方とも同じ位置を二度数えない。
値が疎な場合、観測数は軸の長さから欠損数を引く。値と欠損の位置を順に照合し、
観測された非ゼロ値と観測数を[圧縮列の集計関数](../../lib/std/bioc/sparse.yu)に渡す。
この差が観測済みの 0 の個数となる。独自の関数に観測列を渡す場合は 0 も含む列を作る。

[数値照合](../../tools/bioc/compare_missing.py)と
[R の参照計算](../../tools/bioc/reference_missing.R)は、6×7、9×5、4×4 の整数値を使う。
`MatrixGenerics` 1.22.0 で `matrix`、`DelayedMatrix`、`dgCMatrix` を比べた。
両軸の欠損の有無と `na.rm=TRUE` の合計、平均、分散、標準偏差、最小・最大、中央値、
四分位範囲、絶対偏差の中央値の 1.4826 倍、分位点の 234 結果が一致。
合計と平均は `rowSums` と `rowSums2`、`rowMeans` と `rowMeans2` の両方を列方向も含めて照合した。
各行列について 7 件ずつ、欠損の個数、完全な行・列の番号、行・列別の補完、
重複した選択と転置を経た補完の計 63 結果も Python と一致した。
数値の許容誤差は[共通の比較関数](../../tools/bioc/compare.py)を使う。
遅延読取りは欠損位置を渡されると停止する関数にした。
[回帰検査](../../crates/yu-core/tests/script_stats/bioc_missing.rs)には全位置が欠損の軸、
空の軸、2^53 より大きな添字、欠損を持つ数値ブロックの復元と列の組ごとの観測数も含める。

## 列の組み立てとコピー

`numeric_column` は入力の長さと同じ長さの配列を 2 個用意し、値と観測ビットを同じ位置に書く。
各出力の長さと順番の根拠は [BiocExchange.fill_exact](../../lean/Yulang/BiocExchange.lean)。
空欄と `NA` の初期値は 0 と `false` である。返り値は従来の 2 本のリスト。
`02f461298e` の列の組み立てと変更後を、
[リストのコピー数](2026-12-23-bioc-exchange.md#リスト連結時のコピー)で照合した。
次の入力で `copied_items` が 65,291 から 11 になり、出力は両者とも `(false, 0.0, 1.0)`。

```yulang
use std::stats::table::*
my rows = (0..<256).map: \i -> if i == 0: ["NA"] else: ["1"]
my t = [["x"]]+rows
my col = numeric_column_at 0 t
say: (col.present[0],col.values[0],col.values[255])
```

[回帰検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)は同じ長さの列について
数値の復元と、値・欠損位置の併合にリスト先頭部分の繰り返しコピーがないことを検査する。
配列の複製回数と所要時間の測定は含めない。

## 欠損位置と重みの対応

[BiocMissing](../../lean/Yulang/BiocMissing.lean) の `paired` は、重みと値から
同じ位置を飛ばして組を作る操作が、組を作ってからその位置を飛ばす操作と一致することを示す。
`remaining` は、全体の重みの和と二乗和から欠損位置の寄与だけを引けば、観測位置についての
和と二乗和になることを示す。整数の重みと、同じ単位で整数に換算した浮動小数点の重みに使える。

値が 0 の位置を省いた圧縮列にも、重みが正の観測値 0 が残る。中央値の補間では
この並びの両端の重みが要る。正の重みの位置を母列とし、基準値と異なる観測値の位置、
欠損位置を元の順でそれぞれ抜き出す。母列を先頭から見て、どちらかの列の先頭と一致したら
両方を 1 個進め、初めてどちらにも当たらなかった位置が求める先頭である。
`baseline` と `last_baseline` は、位置の重複がなく、2 列が互いに素のときに
この手続きが該当位置を前後から直接探した結果とそれぞれ一致することを示す。
絶対偏差を使うときは、観測値 0 の偏差と等しい位置を一緒に扱う。

`lake build --wfail Yulang.BiocMissing` と `lake env lean --trust=0` で
[4 件を監査](../../lean/Audit.lean)した。`paired` は `propext`、残りは `propext` と
`Quot.sound` に依存する。丸めと格納形式の変換、実装との対応はこの主張に含めない。
標準ライブラリ内の整数演算、配列と関数を使い、欠損のための言語機能は追加しない。
