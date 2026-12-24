# 欠損行を含む列と左右に分かれた FASTQ の検査（2026-12-24）

対象は `8224c7740d` から `e2aa3628b2` までの変更。[ファイル入出力の前回の検査](2026-12-24-sequence-io.md)に
[接触表で行番号を残す例](../../examples/bioc/pairs.md)と
[左右の FASTQ を別に読む例](../../examples/bioc/fastq.md#r1-と-r2-が別のファイルにある場合)を加えた。
この記録の FASTQ と SRA はすべて人工データである。

## 1 行に値が 0 個または 1 個の列

[§3c.1 の Fold.map](../../spec/03c-control.md)、[§4 の型](../../spec/04-types.md)、
[配列とリスト](../../spec/04b-arrays.md)、[表示](../../spec/07-display.md)の既存の規則を使った。
変換結果を `opt` にすると、リテラルを表示できても `map`、添字アクセス、
`fold []` で値を格納する列の形が決まらない例があった。

```yulang
my text = ["","0","-2","1.5","","100"]
my values = text.map: \s -> s.to_int
say values
say: text.fold []: \acc s -> acc+[s.to_int]
say: (values[0],values[2],values[5])
```

```text
[nil, just 0, just -2, nil, nil, just 100]
[nil, just 0, just -2, nil, nil, just 100]
(nil, just -2, just 100)
```

- [列への格納と復元](../../crates/yu-core/src/effect/nominal/syntax/script/lists/columns/optional.rs)では
  標準 `opt` の宣言を確かめ、`nil` には長さ 0、`just` には長さ 1 を置く。
  `just []` は空リストを 1 個持つ。`nil` では子の値を読まない。
  同名の別の列挙型や通常のリストとは区別する。
- [列の決定](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/columns.rs)では
  `nil` と `just [i,1]` が合流した型の射影を調べる。
  値がすべて欠けている配列で後の代入から子の形を決めるときも、既存の長さを保持する。
  匿名レコードは各供給元のフィールド集合が一致するときに限る。
  仮引数を経る場合は呼び出しごとに実引数の該当部分を参照する。
- [回帰テスト](../../crates/yu-core/tests/script_nested_columns/optional.rs)では
  `array (opt (list (opt int)))` の 67 行に 109 回の代入を行い、
  保存したコピーと代入後の全行を別計算と照合した。CLI でも同じ代入を行い、
  更新前後の配列全体と更新後の各行を Python の結果に照合した。
  [コールバックの検査](../../crates/yu-core/src/effect/nominal/syntax/script/fold.rs)では
  空のリストと 3 件のリストへの 2 回の呼び出しに対応する出力命令が計 2 個で、
  実行時の出力が `0`、`2`、`3` の 3 行だけであることを確認した。

[以前に失敗した二つの局所関数 `next`](2026-12-23-bioc-summaries.md#局所関数名と初期値を分けた再現例)は
どちらも `[1]` になった。`["x"].fold (just 1) (\s x -> s)` は `just 1`、
`["x"].fold nil (\s x -> just x)` は `just "x"` になった。
[空の初期値の検査](2026-12-24-native-hdf5.md#処理系の再現例)も参照。

今回の対象は列の格納、添字、表示、更新である。次の制限は残る。

- `my xs = [nil,just 1,just 2]` に対して、`case xs` の分岐で直接
  `[nil,just a,just b]` を使うと `Unsupported(IdentifierPattern)`、
  `say: xs == xs` は `Branch(Inconsistent)` となった。
  要素を一つずつ `fold` に渡し、各要素を `case` で分ける[集計例](../../crates/yu-core/tests/script_nested_columns/optional.rs)は動作する。
- 独立した関数 `my read_value s = s.to_int` では
  `read_value "12"` に対してレコード型と文字列型が一致しないという診断が出た。
  `my read_value (s:str) = s.to_int` と書くと `just 12` になった。

[同日の追試](2026-12-24-collection-equality.md)で、リスト内の構築子の照合と
等値比較が通るようになった。文字列変換の関数を型注釈なしで参照する例もそちらに示す。

## 左右の FASTQ

[読み出し](../../lib/std/bioc/fastq.yu)は 1 本目の各レコードに対して 2 本目を 1 件進める。
同じ行の検査とレコードの組み立てを両側に使い、未消費の行と行末の断片を入力ごとに保持する。
最後にもう一度 2 本目を読み、余分なレコードや終端のエラーを見落とさないようにした。
ラベルのないペアや、順序の違う 2 本を並べ替えて対応付ける場合は対象外。

[プレビューのテスト](../../crates/yu-core/tests/script_fastq.rs)では、
ハンドラが改行と品質文字の途中で切った断片を左右独立に供給する。
両方の終端と 2 回の close、空入力、末尾の欠落、ID とラベルの矛盾を検査した。
[変換例](../../examples/bioc/fastq/interleave.yu)の出力は
[保存用コマンド](../../tools/bioc/to_fastq.py)で全件成功時にだけ新規ファイルにする。
途中の標準出力や、すでに実行した利用者のコールバックの副作用は取り消せない。

[人工データの照合](../../tools/bioc/compare_fastq.py)では、1,031 組を
通常ファイル同士、通常ファイルと gzip、gzip と通常ファイル、gzip 同士の 4 通りで検査した。
R2 は 64 KiB 境界で UTF-8 文字が分かれるタイトル、70,001 文字の行、終端の改行省略を含む。
各組を交互に並べた 4 行形式の出力が期待値とバイト単位で一致した。
ファイル名と ID に日本語などを含め、ID 中の `é` 1 文字と `e` に結合文字を続けた表記は
一致しないことを確認した。左右いずれかの gzip の末尾を切った場合や、不完全なペアではファイルが残らなかった。

同じ人工データ 2 組をローカル SRA から変換した場合と、R1 と R2 を個別の gzip から
`--mate` で変換した場合も、出力がバイト単位で一致した。
[ペア数と長さ](../../examples/bioc/fastq/count_pairs.yu)は元の SRA と二つの出力ですべて
`(2, 8, 4)` だった。[HDF5 への集計](../../examples/bioc/fastq/lengths_h5.yu)の
件数、総文字数、最長の文字数は、この 3 列でそれぞれ `(4, 12, 4)`、
R1 単独で `(2, 8, 4)`、R2 単独で `(2, 4, 2)` だった。

## 核と検査の範囲

- [NestedColumns](../../lean/Yulang/NestedColumns.lean) の `optional_fold`、
  `optional_read`、`optional_replace` は長さと値の平坦化、1 行の復元、置換を扱う。
- [FastqRecords](../../lean/Yulang/FastqRecords.lean) の `mates_iff` は
  成功と、左右の射影が元の入力全体を再現し全ペアが照合条件を満たすことの同値を扱う。
  `mates_unique` は成功時に件数が等しく結果が順序通りの zip に一致することを扱う。
  照合条件は引数であり、ヘッダーの文法や I/O の成功を証明するものではない。
- `lean/` で `lake build --wfail` が 2,705 ジョブを完了し、
  `lake env lean --trust=0 Audit.lean` が通った。追加した 5 項目の依存公理は
  `propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。
  Rust の処理系全体と核との対応、OS の操作、実測試料、Windows はこの検査の範囲外。

## 再現手順

`hdf5,pdf,read-streams` を有効にした release ビルドで、以下の 36 スイート
2,275 件が通った。前回の 2,259 件がすべて含まれ、欠損行に関する 13 件と
左右の FASTQ に関する 3 件が加わった。失敗、無視、フィルターによる除外はなかった。

`syntax,pdf` の選択したテストは 29 件、`syntax,pdf,read-streams` の 5 スイートは
130 件が通った。前者の CLI は通常の 2 ファイルを照合でき、gzip を渡すと
未提供のホスト機能を示す診断で終了した。出力先の新規ファイルは残らなかった。

```sh
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo clippy --locked --no-deps -p yu-core --features syntax,pdf,read-streams \
    --lib --test script_fastq --test script_nested_columns --test script_pairs \
    --test script_read_stream --test script_hdf5 --message-format short
cargo test --locked -p yu-core --features syntax,pdf --lib \
    --test script_fastq --test script_nested_columns -- prelude::packed:: \
    document::reparsing_a_manuscript_preserves_the_full_surface fold::tests:: \
    optional:: separate_ --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf,read-streams \
    --test script_fastq --test script_file_chunks --test script_read_stream \
    --test script_pairs --test script_nested_columns -- --test-threads=2
tests="script_hdf5 script_float_rows script_file_chunks script_stats script_nested_columns script_arrays script_aliases script_rows script_methods script_shape_diagnostics script_ambient script_reexports script_imports script_modules script_blocks script_handlers script_handler_state script_escape script_operation_callbacks script_reference_annotations script_lists script_list_view script_list_ports script_stored_arrows script_patterns script_text script_choice script_lazy script_ranked_fields script_bind script_tail script_errors cps_runtime script_read_stream script_fastq script_pairs"
set --
for suite in $tests
do
    set -- "$@" --test "$suite"
done
cargo test --release --locked -p yu-core --features hdf5,pdf,read-streams --no-fail-fast "$@" -- --test-threads=2
```

Clippy は完了した。ライブラリに 69 件の警告が残り、上記の対象差分の変更行に警告はなかった。

### 変換と参照値の比較

```sh
export YULANG_CACHE=off OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
out=${CARGO_TARGET_DIR:-target}
cargo build --locked -p yu-core --features syntax,pdf --bin yulang
python3 -B tools/bioc/compare_fastq.py "$out/debug/yulang" --plain
cargo build --release --locked -p yu-core --features hdf5,pdf,read-streams \
    --bin yulang --example math_pdf
cli="$out/release/yulang"
python3 -B tools/bioc/compare_fastq.py "$cli" --sra --hdf5
python3 -B tools/bioc/compare_pairs.py "$cli"
cargo build --locked --manifest-path tools/bioc/yu-hdf5/Cargo.toml --target-dir "$out/bridge"
python3 -B tools/bioc/compare_hdf5.py "$cli" --host --r --native "$out/bridge/debug/yu-hdf5"
python3 -B tools/bioc/check_guide.py "$cli" --write-yu "$out/guide"
python3 -B tools/bioc/check_methods.py "$cli" --write-yu "$out/methods"
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
python3 -B tools/bioc/compare.py "$cli" --hdf5 --write-yu "$out/ref-main"
for group in sparse medians sources summaries randomized
do
    python3 -B "tools/bioc/compare_$group.py" "$cli" --write-yu "$out/ref-$group"
done
```

ここでは Linux x86-64、rustc 1.100.1、`YULANG_CACHE=off` を使用した。
`--sra` は SRA Toolkit 3.4.1 の `latf-load`、`kar`、`fasterq-dump` を使った。
通常のローカル SRA 変換で呼び出すのは `fasterq-dump` だけである。
`--hdf5` の照合には h5py 3.16.0 と NumPy 2.3.5 を使用した。
上の手順では Rscript を PATH に置く。実際の比較では R 4.5.3 の Rscript を `--rscript` で指定した。
比較に使う R のパッケージは [PCA と行列](../../tools/bioc/reference.R)、
[疎行列](../../tools/bioc/reference_sparse.R)、[特異値分解](../../tools/bioc/reference_sources.R)、
[HDF5](../../tools/bioc/reference_hdf5.R) の各スクリプトを参照。

### 数値と入出力

- 通常の FASTQ と gzip の折り返しを変えた 257 件、ローカル SRA から取り出した 4 件、
  空入力を含む HDF5 への集計を確認した。接触表は 4,096 行の順序と重複が保存された。
  実機固有の信号の変換、アラインメントや三次元座標の推定は行っていない。
- [HDF5](../../tools/bioc/compare_hdf5.py) は通常の行列 36 範囲と疎行列 120 範囲を含む。
  HDF5Array 1.38.0、rhdf5 2.54.1、NumPy と行列値や投影の結果を照合し、
  `NA`、`NaN`、負のゼロを区別した。
- [ガイド](../../tools/bioc/check_guide.py)は 31 モジュールの公開関数 571 個、
  型とロール 67 個を確認し、例の実行と読み込みを含む 84 件を検査した。
  [メソッド](../../tools/bioc/check_methods.py)は 433 名の呼び出し 608 件で
  対応する関数または基準値と一致した。
- [描画](../../tools/stats/check_figures.py)はメソッド 25 件と 12 件の寸法と描画命令を比較し、
  PDF 6 ファイル 8 ページ、SVG 21 面を確認した。
- [PCAtools 2.22.4](../../tools/bioc/compare.py) との照合は、密行列、疎行列、特徴量ファイル、
  HDF5 で各 19 例。[BiocSingular 1.26.1](../../tools/bioc/compare_sources.py) は
  特異値分解 23 例と、別の試料の投影を含む主成分分析 21 例が一致した。
- [重み付き中央値](../../tools/bioc/compare_medians.py)は R の並べ替え 3,978 例、
  matrixStats 1.6.0 の中央値と MAD 23,868 個、行・列方向の中央値と MAD 8,820 個が一致した。
  同値の扱いは `min`、`max`、`mean`、`weighted` の 4 種類も含む。
  [疎行列](../../tools/bioc/compare_sparse.py)、[欠損と重み](../../tools/bioc/compare_summaries.py)、
  [乱択法の残差](../../tools/bioc/compare_randomized.py)の検査も通った。

### CLI と Wasm

[参照値の比較](#変換と参照値の比較)の `--write-yu` で出力したガイド 73 本、メソッド 47 本、
数値比較用の入力 154 本の計 274 本は、次の手順で再実行できる。
手元では wasm-bindgen 0.2.130 と Node.js 26.14.0 を使用した。

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$out/pkg" \
    "$out/guide/"*.yu "$out/methods/"*.yu "$out"/ref-*/*.yu
```

上記 274 本に、以前の再現例と派生例 113 本、欠損列 13 本、左右の FASTQ 5 本を加えた。
[出力の比較](../../tools/stats/compare-wasm.mjs)では計 405 本がすべて成功し、
Wasm の初回 `run`、再実行 `rerun` の標準出力がそれぞれ CLI と一致した。
追加の 131 本は手元での確認用であり、上のコマンドの件数には含めていない。
Wasm に渡した FASTQ の例は文字列またはテスト用ハンドラを使う。
ローカルファイル、外部ツール、gzip、HDF5 の実入出力はネイティブ版で検査した。
