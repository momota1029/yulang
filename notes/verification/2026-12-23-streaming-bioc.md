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

処理系の変更 `b0f1736ce2` を含む `2087e8ec9d` の release CLI でも、
`YULANG_CACHE=off` で再現した。次の二つを別々に実行すると、上は `just 1`、
下は最終引数 `hold` の位置で `Unsupported(MlArgument)` になる。

```yulang
my f (s:opt int) (x:str) = s
say: f (just 1) "x"
```

```yulang
my x:opt int = just 1
my hold (s:opt int) (y:str) = s
say: [].fold x hold
```

リスト、配列、範囲と、初期値 `nil`、`just 1`、`(1,just 1)` の例で同じ診断を観測した。
`fold_file_rows`、`fold_file_blocks`、`fold_matrix_market` の内部にも同じ制約がある。
`[].fold` の例では要素を処理する前に問題がある。実装上の確認箇所は
[fold_arg](../../crates/yu-core/src/effect/nominal/syntax/script/fold.rs#L50) の
初期状態の保存と、[snapshot と write](../../crates/yu-core/src/effect/nominal/syntax/script/registers.rs#L293)。
`snapshot` は組・列などをたどるが、`Optional` や列挙値の状態を保存する分岐がなく、
対象外の値では受け取った位置に `unsupported` を返す。`write` での更新も併せて扱う必要がある。
型推論だけに原因を限定できない。ここでは処理系を変更していない。

一方、次の二つは同じ CLI で初期値や引数に型を明記せず実行できた。

```yulang
say: ["x"].fold [] (\s x -> s+[x])
say: ["x"].fold (false,0) (\a v -> (true,1))
```

```text
[x]
(true, 1)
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

## 近似計算の行と列を入れ替える条件

特徴量 × サンプルの一時表を、学習後の中心と尺度で変換したものを D とする。
一つの走査で各行に対する複数の内積 D v をまとめて計算できる。別の走査では、
同じ行に重みを掛けて各サンプルへ加えると Dᵀu が得られる。
`BiocFiles.action_swap` と `transpose_pairing` はこれらの積について
⟨D v, u⟩ = ⟨Dᵀu, v⟩ を、`total_by_axis` はすべての要素の二乗和が
和を取る軸の順番に依存しないことを示す。これにより寄与率の分母は D v の最初の走査に
まとめられる。3 定理を `lake build --wfail Yulang.BiocFiles` と
`lake env lean --trust=0 --stdin` で検査した。依存公理は
`propext, Classical.choice, Quot.sound`。近似の誤差限界、数値誤差、
各積に対応するプログラムの正しさを証明したものではない。

### 一時表に対する近似法の照合

`compare_files.py` から `compare_randomized.py` と共通の合成例 15 条件を使った。
疎行列の空の行をまとめる処理は使わず、全サンプルに対して同じ初期乱数を発生させ、
NumPy の QR と SVD で独立に計算した部分空間と比較した。寄与率と標準偏差、
選んだ方向の直交性と射影、学習得点、同じ表の再射影と特徴量を逆順にした新しい
3 サンプルの射影について、相対許容差 2e-9、絶対許容差 2e-10 で一致した。
近似値と通常法の差の上限を測る試験ではない。
`bioc_files` は設定の不正を入力の読み出し前に検出する例と、4 サンプルに
3 方向を使って注釈と寄与率を確かめる例を含む 16 件が通った。

テキストの復号と数値の一時保存は 1 回。部分空間を使う分岐では、特徴量の選択後に
列変換の決定で 1 回、候補の生成と二乗和の計算で 1 回、反復ごとに 2 回、最後の
射影で 1 回、選択行を読む。サンプル数 n、選択済み特徴量数 p、候補の本数 w、
反復数 t のとき、1 方向ずつ読み直す `O(npw(t+1))` 個の値の読み出しを
`(3+2t)np` 個にまとめる。各積の算術は計 `O(npw(t+1))`。
さらに二重の直交化、幅 w の QR とヤコビ法、選択した方向の回収を行う。
この分岐の時間や速度比は測っていない。

## 幅の大きな表の名前検査

`BiocFiles.first_bad_header` は、列名を初出順に整数に変換してからの検査と、
列ごとに既出かどうか調べる検査が、最初の問題の位置と種類（空欄か重複か）で一致する
ことを示す。問題のない接頭部では列位置と初出番号が等しく、重複が出た最初の位置で
初出番号がその位置より小さくなる。空欄を先に判定する。
`lake build --wfail Yulang.BiocFiles` と `lake env lean --trust=0 --stdin` で検査し、
依存公理は `propext, Classical.choice, Quot.sound`。
`factor` が初出順の番号を返すことを前提とし、ハッシュ表の実装自体は扱わない。

16 列以下では直接の比較を残し、比較は最大 120 組。17 列以上では
`std::stats::group::factor` の番号を読む。辞書の構築は入力のバイト数と実際に調べた
スロット数に応じた処理を要し、追加領域は列数に比例する。ハッシュが集中した場合の
検索回数まで線形とは限らない。1 万列の正常な見出しを 1 回検査するとき、
従来の二重ループで実行していた 49,995,000 組の直接比較を省く。時間は計測していない。

`script_stats` の `preparation` 6 件で 16 列と 17 列の境界、空欄と重複の前後関係、
128 個の異なる名前の最初の候補スロットが一致する例、最後に重複がある例を確認した。
以下の入力でも長さと両端が `(10000, 観測0, 観測9999)` になった。

```yulang
use std::stats::table::*
my ids = (0..<10000).map: \i -> "観測%{i}"
my names = builtin::str_join ids ","
my t = delimited "," names
say: (builtin::length t[0],t[0][0],t[0][9999])
```

## サンプル方向の分割

特徴量ごとに n 個の観測値を、幅の上限 b として `m = ceil(n/b)` 個に分ける。
各片の保存幅は `w = ceil(n/m)`。最後の片だけ末尾に 0 を補い、格納場所を固定幅にする。
`w ≤ b` かつ `(m−1)w < n ≤ mw` で、末尾の余りは m 個未満。
番号 j の特徴量の片 i は一時表の `jm+i` 行目になる。
`BiocFiles.tile_position` はそれ以前の各特徴量の片数が等しいときの読み出し位置を、
`tile_values` は元の長さで切った片を変換してつなぐと列の順序と値が保たれることを扱う。
`lake build --wfail Yulang.BiocFiles` と `lake env lean --trust=0 --stdin` で検査した。
依存公理は `propext, Quot.sound`。実際のパディングを除く長さが正しく渡されること、
ホストの幅や格納動作はこれらの主張の前提に含む。

### 格納と読み出しの確認

サンプルが特徴量より多い場合も、選んだ全行のメモリ展開を省いた。テキストの読み出しは
1 回。保存時に元の行数 × m 回、通常法の学習時には選択行数 × m 回の取得を 3 回
（列変換、三角化、軸の回収）行う。各片の幅は w で、最後の端数だけを読み飛ばす。
幅を小さくするとホストとの往復は増える。分割と保持範囲は[手引き](../../examples/bioc/files.md)を参照。

- `bioc_files::split_feature_rows_drop_padding_before_both_scaling_and_sample_projection`
  では 7 観測、最大幅 3 の末尾に埋める 2 要素を除き、列ごとの中心 10 と 20、
  標準化前後の標準偏差、得点、寄与率 90% と 10% を確認した。
- `tools/bioc/compare_files.py` で、8 特徴量 × 1,027 サンプルの整数に 100 万を足した。
  1 行を通常法では最大幅 37、近似法では 64 で分割し、先頭ブロックが一時ファイルに移る。
  観測数、3 成分の標準偏差、寄与率、負荷量の張る部分空間への射影、先頭と
  分割境界の前後と最後の 2 サンプルの得点を NumPy と照合した。

## 同じ入力を縦横両方で照合する

[compare_files.py](../../tools/bioc/compare_files.py) は、通常法の各入力を観測 × 特徴量と
特徴量 ID 付きの特徴量 × 観測の両方で書き出す。予測先では学習時と逆順に特徴量を並べる。
最初の 2 観測を入れ替えたものに、先頭と末尾の中点を加えて、学習に使っていない値も検査した。
`fit_file_pca` と `pca_feature_file` のそれぞれで、NumPy の特異値から
標準偏差・寄与率を計算し、返された負荷量の直交性、固有方程式、学習時と予測時の得点を照合した。
相対・絶対許容差はともに 2e-10。観測が行なら特異値のみの計算も、特徴量が行なら学習用ファイルの再射影も検査した。

```sh
out=${CARGO_TARGET_DIR:-target}
python3 -B tools/bioc/compare_files.py "$out/release/yulang" --shapes
```

`--shapes` で種 1807 の 48 条件を追加した。観測数と特徴量数の組 12 通りで、
中心化と尺度調整の有無をそれぞれ組み合わせ、分割幅を変えた。最小は 2 観測 1 特徴量。
列ごとに大きさの異なる単位での尺度調整と、1e16 の共通基準を除く中心化を含む。
元の 12 条件と合わせて各向き 60 件、別に一時保存の境界をまたぐ 2 件と
近似法 15 件の計 137 件が成功した。
