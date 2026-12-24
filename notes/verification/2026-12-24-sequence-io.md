# FASTQ・ローカル SRA・接触表と疎行列の入出力の検査

基点は `7f7d7ef728`。Linux x86-64 で、人工的な文字列と数値だけを使った。
[FASTQ と SRA](../../examples/bioc/fastq.md)、
[Hi-C の接触表](../../examples/bioc/pairs.md)、
[疎行列のグループ](../../examples/bioc/hdf5.md#疎行列のグループを直接読む)に使用例がある。
入力の形式と検査範囲を分け、装置の信号からの変換、配列の解釈、立体構造の推定は扱っていない。

## 入力と出力の寿命

[ホスト効果の仕様](../../spec/08-errors-std.md)に従い、
[read_stream](../../lib/std/io/read_stream.yu) の処理はネイティブ版の
`read-streams` で有効になる。通常のファイルは従来の `file` で読み、
[行の結合](../../lib/std/io/file.yu)を共用する。ハンドラの用意した入力は通常ビルドと Wasm でも使える。

- [入力の管理](../../crates/yu-core/src/effect/nominal/syntax/script/host/read_stream.rs)では
  1 回の実行で ID を再利用しない。読み出すたびに現在の入力位置が進む。64 KiB までの読み出しに
  UTF-8 の最後の文字の不足分だけを加える。連結 gzip、途中の空のメンバー、末尾の切断、
  CRC エラー、余分なバイト、不正な UTF-8、終了済みと閉じた ID を検査した。
- [SRA 用の子プロセス](../../crates/yu-core/src/effect/nominal/syntax/script/host/read_stream/sra.rs)は
  ローカルの通常ファイルの絶対パスを `fasterq-dump` に渡す。出力が尽きた後に終了コードを確認する。
  [ホストのテスト](../../crates/yu-core/tests/script_read_stream.rs)では、標準出力に書いてからの異常終了、
  読み切る前の明示的な解放と実行中止、一時ディレクトリの削除を確認した。
  途中で閉じた入力の末尾は検査しない。
- [変換コマンドの出力](../../tools/bioc/atomic_output.py)は同じ出力先の一時ディレクトリに置き、
  CLI の成功とファイルの同期後にハードリンクで公開する。変換前からあるファイルと、
  変換中に別の書き手が作ったファイルのどちらも保持した。標準出力へ直接書く場合は
  検査が終わるまで一部のデータが見えることがある。強制終了や電源断からの復旧は対象外。

## 形式ごとの照合

Python 3.14.4、NCBI SRA Toolkit 3.4.1、h5py 3.16.0、NumPy 2.3.5、
R 4.5.3、HDF5Array 1.38.0、rhdf5 2.54.1 を使用した。

| 入力 | 結果 |
| --- | --- |
| [FASTQ](../../tools/bioc/compare_fastq.py) | 配列と品質を異なる位置で折り返した 257 件。表示可能な空白以外の ASCII 94 種、64 KiB 境界をまたぐ UTF-8、LF と CRLF の混在、最後の改行の省略を含む。通常ファイルと連結 gzip で 4 行形式の期待値にバイト単位で一致した。70,001 文字の行も確認した。 |
| [交互に並ぶペア](../../crates/yu-core/tests/script_fastq.rs) | `/1` と `/2`、説明欄の `1:` と `2:`、両方がある場合の矛盾、ID の不一致、逆順、片方の欠落を検査した。別々の 2 ファイルの照合は含まない。 |
| ローカル SRA | `latf-load` と `kar` で 4 件を格納した。名前を保存する場合と省く場合について、実際の `fasterq-dump` を通した出力の ID、配列、品質、順序を照合した。不正なアーカイブでは出力が残らなかった。 |
| [HDF5 集計](../../examples/bioc/fastq/lengths_h5.yu) | 通常、gzip、SRA の順に各列の件数 4、総文字数 12、最長 4 が一致した。空の列は `0, 0, NA`。行名、列名、R の `NA` のビット列を照合し、重複した列名、既存の出力、2 列目の切断でも公開しないことを確認した。 |
| [接触表](../../tools/bioc/compare_pairs.py) | 4DN v1.0 と pairtools v1.0.0 のヘッダー、長さの省略、200 個の名前、上限、未確定の端、空の末尾列を検査した。連結 gzip の 4,096 行のうち両端に位置があるのは 2,048 行。重複、順序、追加列が保存された。 |

[疎行列の直接入力](../../tools/bioc/yu-hdf5/matrix/src/compressed.rs)は CSR と CSC の
全索引を開くときに検査する。整列済みの区間では直前の添字を保持する。
順序が逆転した区間だけ、その区間の先頭からの添字を集合に入れる。
作業領域には読み出し用ブロックと、必要な場合に 1 行または 1 列分の集合を使う。
値は要求された範囲だけを変換し、保存されていない位置は 0 にする。

- [Rust の検査](../../tools/bioc/yu-hdf5/matrix/tests/compressed.rs)で
  2 億行、4 列、保存位置 5 件の表の右下 3 行 3 列を読み、`NA`、`NaN`、負のゼロを確認した。
  同じ座標のゼロ同士、欠損同士、4,096 件の境界をまたぐ非隣接の重複はいずれも開く時点で中止した。
- [比較](../../tools/bioc/compare_hdf5.py)では 5 種の格納方法を両向きでそれぞれ 2 範囲、
  計 20 範囲照合した。変換コマンドでは疎行列 120 範囲を照合した。
  HDF5Array と rhdf5 の軸、欠損の種類、PCAtools に合わせた特徴量、射影と得点も確認した。
  以前の [密行列と処理系の照合](2026-12-24-native-hdf5.md)も参照。

## FASTQ での文字の検査

配列と品質の各バイトを一度ずつ検査する部分を比較した。
`5259379d52` は整数のリストを作りスクリプトで走査し、`42a08b82a9` は
借用した文字列のバイトを内部の `str_graphic_width` で走査する。
どちらも検査する文字数に比例する。後者では検査用の整数リストが要らない。
スクリプトから直接この内部操作に依存できないことも検査した。

Core i7-12700 の CPU 13、rustc 1.100.1、`YULANG_CACHE=off` で
[比較用プログラム](../../tools/script-time/fastq.py)を使用した。
1,280,938 バイトの通常ファイルに長さ 151 の人工レコードを 4,096 件入れ、
同じ `fold_fastq` の結果 `(4096, 618496)` を照合した。
それぞれ 1 回の準備実行の後、順番を交互にして 3 組を測定した。
表内は中央値と最小値から最大値。計測用プロセス 2 個での経過時間は 6.105 秒。

| 指標 | 整数リスト | 借用した文字列 |
| --- | ---: | ---: |
| 実行時間（ms） | 1,181.849（1,091.819–1,252.587） | 70.583（67.059–72.663） |
| 準備・コンパイル・終了込み（ms） | 1,248.004（1,153.687–1,304.264） | 131.100（130.304–134.562） |
| 最大常駐メモリ（KiB） | 23,356（23,356–23,356） | 23,340（23,184–23,340） |

この通常ファイルの集計で実行部分の中央値の比は約 16.7 倍。
gzip の展開、SRA、HDF5、他の長さや実データについての性能比較は行っていない。
再現時はそれぞれの版を `cargo build --release --locked -p yu-core --features read-streams --lib --bin yulang`
でビルドし、別々の `release` ディレクトリを指定する。

```sh
python3 -B tools/script-time/fastq.py "$old" "$new" --cpu 13
```

## 核と実装の検査範囲

[Hdf5Tables](../../lean/Yulang/Hdf5Tables.lean) では、疎な座標の一意性と
明示値・暗黙のゼロの読み出しを扱う。[ReadStreams](../../lean/Yulang/ReadStreams.lean)
は断片の順序、終了時の成功と遅れて判明する失敗、閉じた ID と他の ID の独立性を扱う。
[FastqRecords](../../lean/Yulang/FastqRecords.lean) は表示可能な文字の範囲、
オフセットの往復、空でない品質行を必要な文字数まで消費する境界を扱う。
`lean/` で `lake build --wfail` が 2,705 ジョブを完了した。
`lake env lean --trust=0 Audit.lean` で今回追加の 14 項目を確認した。
依存公理は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。
テキスト全体の構文解析、処理系の表現、HDF5、圧縮形式、子プロセスと OS の振る舞いは
これらの定理の外にある。Windows と実際の測定ファイルでは検査していない。

### 再現コマンド

`hdf5,pdf,read-streams` の release で 36 スイート 2,259 件が通った。
通常の `syntax,pdf` で入力・表関連 79 件、エディタと索引 25 件、標準ライブラリの
事前解析と原稿の再解析 4 件を確認した。ネイティブ入出力関連の 28 件は
同梱 HDF5 と共有 HDF5 1.14.6 のそれぞれで通った。独立の変換ツールと共通部では
16 件が通り Clippy の警告はなかった。厳密な `--experimental-cps` での
`use` 宣言を含むプログラムは対象外。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
tests="script_hdf5 script_float_rows script_file_chunks script_stats script_nested_columns script_arrays script_aliases script_rows script_methods script_shape_diagnostics script_ambient script_reexports script_imports script_modules script_blocks script_handlers script_handler_state script_escape script_operation_callbacks script_reference_annotations script_lists script_list_view script_list_ports script_stored_arrows script_patterns script_text script_choice script_lazy script_ranked_fields script_bind script_tail script_errors cps_runtime script_read_stream script_fastq script_pairs"
set --
for suite in $tests
do
    set -- "$@" --test "$suite"
done
cargo test --release --locked -p yu-core --features hdf5,pdf,read-streams --no-fail-fast "$@" -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_fastq --test script_file_chunks \
    --test script_hdf5 --test script_pairs --test script_read_stream -- --test-threads=2
for h5 in hdf5 hdf5-system
do
    cargo test --locked -p yu-core --features "$h5,pdf,read-streams" --test script_hdf5 \
        --test script_pairs --test script_fastq --test script_read_stream -- --test-threads=2
done
manifest=tools/bioc/yu-hdf5/Cargo.toml
cargo fmt --all --manifest-path "$manifest" --check
cargo test --locked --manifest-path "$manifest"
cargo clippy --locked --manifest-path "$manifest" --all-targets -- -D warnings
```

```sh
out=${CARGO_TARGET_DIR:-target}
cargo build --release --locked -p yu-core --features hdf5,read-streams --bin yulang
cli="$out/release/yulang"
python3 -B tools/bioc/compare_fastq.py "$cli" --sra --hdf5
python3 -B tools/bioc/compare_pairs.py "$cli"
cargo build --locked --manifest-path tools/bioc/yu-hdf5/Cargo.toml --target-dir "$out/bridge"
python3 -B tools/bioc/compare_hdf5.py "$cli" --host --r --native "$out/bridge/debug/yu-hdf5"
```

`--sra` の検査にはアーカイブ作成用の `latf-load`、`kar` と変換用の `fasterq-dump` が必要。
`--hdf5` の検査は h5py と NumPy を使う。通常ビルドでは上の FASTQ と接触表の
検査をそれぞれ `--plain` だけで実行した。

### 周辺との照合

[前回の再現手順](2026-12-24-native-hdf5.md)で CLI の機能を `hdf5,pdf,read-streams` にして、
次の範囲を再確認した。

- [利用例](../../tools/bioc/check_guide.py)は 31 モジュール、公開関数 569 個、
  型とロール 67 個、実行・読み込み検査 82 件。[メソッド](../../tools/bioc/check_methods.py)は
  431 名の呼び出し 606 件。描画命令は 25 件と 12 件、PDF は 6 ファイル 8 ページ、SVG は 21 面。
- [PCAtools 2.22.4](../../tools/bioc/compare.py) は密行列、疎行列、特徴量ファイル、HDF5 の各 19 例、
  [BiocSingular](../../tools/bioc/compare_sources.py) は SVD 23 例、PCA 21 例が一致した。
  [疎行列](../../tools/bioc/compare_sparse.py)、[中央値](../../tools/bioc/compare_medians.py)、
  [重みと欠損](../../tools/bioc/compare_summaries.py)、[乱択法](../../tools/bioc/compare_randomized.py)
  の比較も通った。
- Wasm で動かせるガイド 71 本、メソッド 47 本、数値比較用の入力 154 本、
  手元の再現例と派生例 113 本の計 385 本で、[初回と再実行の標準出力](../../tools/stats/compare-wasm.mjs)
  がすべて CLI と一致した。ファイルを開くホスト機能はネイティブ版で確認した。
  Wasm 側で検査した連続読み出しはハンドラが断片を返す例である。
