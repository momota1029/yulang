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
