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
