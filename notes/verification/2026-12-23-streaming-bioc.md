# 数値行列をファイルから分割して読む

## Matrix Market のレコードと対称成分

[分割読込みの規則](../../spec/08-errors-std.md)に従い、正常な UTF-8 のファイルが
処理中に変化しなければ、`fold_lines` は一括で読んだ後の `lines.fold` と同じ順番で各行を渡す。
[Statistics.chunks](../../lean/Yulang/Statistics.lean) はデータを複数のかたまりに分けて
同じ純粋な畳み込みを続けても結果が変わらないことを扱う。

[BiocSparse.expanded_fold](../../lean/Yulang/BiocSparse.lean) では、検査を終えた各行を
出力なし、座標 1 個、座標と転置位置の組のいずれかで表す。順に手続きを適用した結果は
展開した全座標の列を同じ順に畳み込んだ結果に一致する。対角の重複や反対称の符号の正しさ、
テキストからの変換、異常時の効果、浮動小数点演算はこの等式に含まない。
入力ファイルに誤りがあった場合、途中までの処理の効果が残る。`read_mtx` では
状態を座標列にしてからまとめて圧縮し、`fold_mtx` は利用側の状態をそのまま進める。

### 検査

- `lake build --wfail Yulang.BiocSparse` と `lake env lean --trust=0 --stdin` で
  `expanded_fold` を検査した。依存公理は `propext` と `Quot.sound`。
- [実ファイル試験](../../crates/yu-core/tests/script_file_chunks/bioc_files.rs)で CRLF と数値の途中の分割、
  64 KiB を超えるコメントと UTF-8、末尾改行のない記録、重複の相殺、対角外の反対称成分を検査した。
  さらに途中終了、後続の不正バイト、再開時の状態、物理行番号、見出しだけの 0 件の入力を検査した。
  正常な結果が返る前に入力末尾の件数まで照合する。複数箇所に誤りがある場合は、
  先に読んだ座標のエラーが末尾で分かる件数不一致より先に報告され得る。
- `python3 -B tools/bioc/compare_sparse.py "$cli"` で Matrix 1.7.6、
  sparseMatrixStats 1.22.0、SparseArray 1.10.10 の参照値と照合した。
  30 種の集計と、実数、対称、位置のみ、空の各ファイル、binary64 の両端の往復が通った。

### 初期値の型を決める位置

`fold_mtx p [] push` で `push` が `(int,int,float)` のリストを作るときも、
呼び出し側の初期値に注釈は不要。最初に `consume_lines [] initial step` で空の接頭部を
処理し、コールバックから列の型が決まった状態をファイルのループへ渡す。空の接頭部で
コールバックが実行されないことは 0 件の入力でも検査した。検証元は `fc9b0a93d9`。

次の独立した式は同じ版の CLI で `Unsupported(MlArgument)` になった。
`opt int` を初期値とコールバック引数の両方に明記した場合も同様。
ここでのファイルの読込みは寸法を読み終えたかを `bool` で保持する。
処理系の一般の `opt` の扱いはこの変更の対象に含めていない。

```yulang
say: ["x"].fold (just 1) (\s x -> s)
```

## 行番号付きの数値ブロック

[BiocFiles](../../lean/Yulang/BiocFiles.lean) の `next_index` は、先頭位置が `i` のブロックを
処理すると次の位置が `i + ブロック長` になることを扱う。`indexed_blocks` は各ブロックを
同じ行処理で畳み込んだとき、ブロックをつないで最初から畳み込んだ場合と結果と位置が一致する
ことを示す。入力は復号済みのデータ行で、先頭位置は 0 から数える。表の見出し、空行、
引用符内部の改行は 1 観測に数えない。任意のブロック処理に分割不変性を主張するものではない。
`lake build --wfail Yulang.BiocFiles` と `lake env lean --trust=0 --stdin` で検査した
この 2 定理の依存公理は `propext` と `Quot.sound`。

## 切片を付けた QR 分解と中心化

列を 0 始まりで数え、行列の第 0 列にすべて 1 の切片を置く。
三角化の結果を先頭行 `t` とそれ以降の行 `S` に分ける。
入力と三角化後のすべての列間内積が等しく、`S` の第 0 列がゼロとする。
`t[j] = t[0] c[j]` なら、元の第 j 列の和は `観測数 × c[j]` に等しい。
すべてのデータ列でこの関係を満たす `c` を引いた行列と、`S` のデータ列では
各列間の内積が等しい。最後に列別に尺度を掛けると第 i 列と第 j 列の内積は
両列の倍率の積だけ変わる。このため、列の中心を取り除いて標準化するときにも、
小さい三角行列から右特異ベクトルと特異値を計算できる。

[BiocFiles](../../lean/Yulang/BiocFiles.lean) の `centered_gram`、`zero_first`、
`intercept_mean`、`remove_intercept`、`scale_columns` が対応する。
可換環で列の内積の保存を前提とした主張で、実際の丸めや分解自体は対象外。
三角化側の条件は [BiocSparse.gram_blocks](../../lean/Yulang/BiocSparse.lean) を参照。
この 5 定理の単体検査での依存公理は `propext, Classical.choice, Quot.sound`。

## 数値表とファイルからの学習の照合

```sh
cargo test --locked -p yu-core --features syntax --test script_file_chunks -- bioc_files::
python3 -B tools/bioc/compare_files.py "$cli"
"$cli" run examples/bioc/files/pca.yu
```

ネイティブの 11 件で Matrix Market に加え、区切り、ヘッダー省略、BOM、入力ブロックを
またぐ引用符内の改行、空ファイルと見出しだけの表、エラー行番号、列の照合、
二乗や差があふれる値の標準化、全成分の分母を検査した。
`fold_file_rows` と `fold_file_blocks` の時点で行またはブロックを集約する。
保持範囲や複数回の読み出しは[ファイルの手引き](../../examples/bioc/files.md)に記載した。

NumPy 2.3.5 と照合した 12 条件は、分割幅 1、末尾の端数、一括、横長、非中心化での尺度調整、
調整なし、1e16 の共通基準、列ごとの尺度差、中心化の途中であふれる値、重複した特異値、
階数 1、139 行の表。特異値全体、標準偏差、寄与率、軸の直交性、固有方程式、
学習と列を逆順にした別ファイルへの予測を検査した。得点は Yulang が返した軸と
独立に変換した入力の積に対して照合し、向きや重根内の基底は固定しなかった。
相対・絶対許容差はともに 2e-10。計測したメモリ上限や任意の入力に対する誤差限界ではない。

## 特徴量が行の表と得点の回復

`BiocFiles.selected_read` は、保存した行が指定した元の位置の行と等しければ、
選択・並べ替え後の変換も同じことを述べる。保存側の前提は
[数値行の一時保存](../../spec/08-errors-std.md)の規則に従う。
行の読み出し自体とラベル対応を証明したものではない。

中心化などを終えた特徴量 × サンプル行列を D とする。`gram_action` は
DᵀD v の各成分を、各行 r ごとに内積 r v を計算して足す形に直す。
`dual_scores` は D v = d u と DᵀD v = d² v を仮定し、d が消去可能なとき、
得点 Dᵀu が d v と一致することを示す。実装では三角化でサンプル側の軸 v を求め、
行を順に使って負荷量側の軸 u を回復する。ゼロ成分の基底補完や丸めはこの主張の対象外。
`score_fold` は、別のサンプルの得点を選択済みの特徴量順に足し込む式と
一つの内積の一致を扱う。以上は `lake build --wfail Yulang.BiocFiles` と
`lake env lean --trust=0 --stdin` で検査した。依存公理は
`propext, Quot.sound`、後ろ 3 定理ではさらに `Classical.choice`。

### 特徴量ファイルの実行確認

- `script_file_chunks` の `bioc_files::feature_` 3 件で ID 列とサンプル列の分離、
  注釈の照合、定数の行を除いてからの標準化、元の行番号、特徴量の不足と重複、別の地点への
  射影を確認した。注釈と入力は異なる順にし、学習時と予測時の ID 列の位置も変えた。
- `tools/bioc/compare.py` の `check_feature_files` から R の PCAtools 2.22.4 と
  19 例を照合した。見出し付き CSV から学習し、選んだ特徴量だけを逆順にし、
  余分な行を加えた TSV に射影した。保持行、標準偏差、寄与率、負荷量と得点、直交性、
  重根での射影と寄与、全成分がある場合の再構成の判定はメモリ上の入力と共通。
- `tools/bioc/compare_files.py` に 1,031 特徴量 × 8 サンプルの例を追加した。
  現行のネイティブホストは 8 個の binary64 を 1,024 行書き込むと 64 KiB の先頭ブロックを
  一時ファイルに移す。分散順で選んだ 10 行に、その先頭、境界の前、末尾を含めた。
  3 成分の標準偏差、寄与率、得点、同じファイルへの再射影を NumPy と照合した。
- `tools/bioc/check_guide.py` は `files.md` の CLI 用コードと `files/*.yu` も実行し、
  ローカルのファイルを開く入力を Wasm 再生用の出力から外す。
