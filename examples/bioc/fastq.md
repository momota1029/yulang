# FASTQ とローカル SRA の読み出し

`std::bioc::fastq` は、入力を先頭から読み、名前・配列・品質文字をレコード単位で渡す。
RNA-seq、single-cell RNA-seq、single-nucleus RNA-seq、ChIP-seq、Hi-C でも、
すでに FASTQ か SRA になっているデータを扱う入口は共通である。
装置固有の信号の読み取り、サンプルの振り分け、アラインメント、立体構造の推定は行わない。

## 1 件ずつ読む

入力は `FastqSource` のメソッドまたは同名の関数で処理する。`fold_fastq` は
状態、0 始まりの番号、`fastq_record` を順にコールバックへ渡す。
以下のデータは形式を確かめるために作った短い例である。

```yulang
use std::bioc::fastq::*

my input = fastq_text "@a/1 note\nAC\n+a/1\n@+\n@a/2\nG\n+\nI\n"
my count (n,total) i (r:fastq_record) = (n+1,total+r.sequence.len)
say: input.fold_fastq (0,0) count
say: input.fold_fastq nil: \first i r ->
    if i == 0: just r.fastq_id else: first
```

```text
(2, 3)
just "a/1"
```

| 入力 | コンストラクタ | 値の型 | 読み出しに使うもの |
| --- | --- | --- | --- |
| 文字列 | `fastq_text text` | `fastq_string` | メモリ内で完結 |
| 通常の `.fastq`・`.fq` | `fastq_file path` | `fastq_path` | 標準の `file` |
| `.fastq.gz`・`.fq.gz` | `gzip_fastq path` | `fastq_archive` | `read_stream` |
| ローカル `.sra` | `sra_file path` | `fastq_archive` | `read_stream` と `fasterq-dump` |

ファイル名は `std::text::path::path` にして渡す。ファイルを開くのは計算を始めるときで、
もう一度 `fold_fastq` を呼ぶと先頭から読む。たとえば次のコードで件数を数える。

```yu
use std::bioc::fastq::*
my path = std::text::path::of_bytes: std::text::str::to_bytes "sample.fastq.gz"
my input = gzip_fastq path
say: input.fold_fastq 0: \n i r -> n+1
```

## 配列で読む

`read_fastq` は全件を `array fastq_record` にする。文字列から直接配列を得るには
`parse_fastq` が使える。`fold_fastq_blocks` は指定件数までを配列にし、
ブロックの先頭番号と一緒に渡す。最後の端数も渡し、空のブロックは渡さない。
大きな入力には `fold_fastq` または `fold_fastq_blocks` を使う。

```yulang
use std::bioc::fastq::*

my text = "@r1 first\r\nA\r\nC\r\n+r1\r\n@\r\n+\r\n@r2\nN\n+\nI\n@r3\nT\n+\n!"
my reads:array fastq_record = parse_fastq text
say: (reads[0].header,reads[0].sequence,reads[0].plus,reads[0].quality)
say reads[0].fastq_phred33
say reads[1].fastq_phred64
my src = fastq_text text
say: src.fold_fastq_blocks 2 []: \a start block ->
    a+[(start,builtin::length block,block[0].fastq_id)]
```

```text
(r1 first, AC, r1, @+)
[31, 10]
[9]
[(0, 2, r1), (2, 1, r3)]
```

- `header` は先頭の `@` を除いたタイトル全体。`fastq_id` は最初の空白またはタブの前までを返す。
  `plus` は区切り行の先頭の `+` を除いた部分で、空、ID またはタイトル全体を受け付ける。
- `sequence` と `quality` は改行を除いた文字列。LF、CRLF、末尾の改行なし、
  複数行に分かれた配列と品質を読める。`quality` は配列と同じ文字数まで読むので
  `@` や `+` で始まっても次のレコードとは解釈しない。
- 配列と品質には空白を除く表示可能な ASCII を使い、配列中の `@` と `+` は認めない。
  生物種やアルファベットの妥当性は検査しない。空ファイルは 0 件。
  空の ID、空行、長さの不一致、途中で終わったレコードなどでは、1 始まりのレコード番号を付けて中止する。
- `fastq_phred33` と `fastq_phred64` は明示したオフセットを引いて `array int` を返す。
  入力の方式は推測しない。負になる文字は拒否する。旧 Solexa の尺度変換は含まない。
  [FASTQ の表現と品質値の違い](https://pmc.ncbi.nlm.nih.gov/articles/PMC2847217/)も参照。

## 交互に並ぶペアを読む

同じファイルに 1 番目と 2 番目のリードが交互に並ぶ場合は、`fold_fastq_pairs` を使える。
状態、0 始まりのペア番号、`fastq_pair` を順に渡す。`id` は共通の ID で、
`first` と `second` は元のタイトルを含む `fastq_record` である。

```yulang
use std::bioc::fastq::*

my text = "@r/1\nAC\n+\n!@\n@r/2\nNA\n+\n+#\n@item 1:N:0:X\nA\n+\n@\n@item 2:N:0:X\nT\n+\n+"
my step a i (p:fastq_pair) = a+[(i,p.id,p.first.sequence,p.second.quality)]
say: (fastq_text text).fold_fastq_pairs [] step
```

```text
[(0, r, AC, +#), (1, item, A, +)]
```

ID の末尾の `/1`・`/2` または説明の先頭の `1:`・`2:` で順序を確かめる。
両方ある場合は両方を検査する。印がない場合、異なる ID、逆順、片方の欠落では中止する。
単独のリードや 3 件以上の組が混じる入力には `fold_fastq` を使う。
[ペア数と左右の総文字数を数える例](fastq/count_pairs.yu)は通常の FASTQ、gzip、SRA で同じ手続きを使う。
Hi-C で両端の位置を持つ[接触表の `.pairs`](pairs.md)は別の形式である。

## R1 と R2 が別のファイルにある場合

`fold_fastq_mates initial step left right` は左の 1 件と右の 1 件を入力順に照合する。
`step` の引数は、状態、0 始まりのペア番号、`fastq_pair` の順である。
どちらも空なら初期値を返す。左右の件数が違う、同じ位置の ID が違う、
ラベルがない、または順序が逆の場合は中止する。ID を使った並べ替えや欠落行の補完は行わない。

```yulang
use std::bioc::fastq::*

my left = fastq_text "@r/1 note\nNN\n+r/1\n!@\n@b 1:N:0:X\nG\n+\n~"
my right = fastq_text "@r/2\nT\n+\n+\n@b 2:N:0:X\nN\nA\n+\n@I"
my step a i (pair:fastq_pair) = a+[(i,pair.id,pair.first.sequence,pair.second.quality)]
say: left.fold_fastq_mates right [] step
```

```text
[(0, r, NN, +), (1, b, G, @I)]
```

`print_fastq_mates left right` は照合した各組を 1 番目、2 番目の順で標準出力に書く。
入力ごとに改行の位置や折り返しが違ってもよい。ファイルはチャンク単位で読み、
次のレコードのために未消費の行と行末の断片を保持する。
上の例では結果をリストに集めた分のメモリが別に必要になる。

R1 と R2 を 1 ファイルにまとめる場合は、次節のビルド後に `--mate` で R2 を指定する。
[変換例](fastq/interleave.yu)は入力ごとに通常の FASTQ と gzip を切り替える。
両方の終端を確かめる前に失敗した場合、保存用スクリプトは出力ファイルを作らない。
すでにコールバックが行った処理や標準出力への書き込みは取り消せない。

```sh
python3 tools/bioc/to_fastq.py --cli "$cli" reads_R1.fastq.gz interleaved.fastq --mate reads_R2.fastq.gz
"$cli" run examples/bioc/fastq/count_pairs.yu -- interleaved.fastq
```

## 通常の FASTQ に変換する

`format_fastq` は 1 件を検査して末尾に LF のある 4 行の文字列にする。
`print_fastq` は検査したレコードを順に標準出力へ送る。行の折り返しと改行を正規化し、
タイトル、区切り行の文字、配列、品質を保つ。

```yulang
use std::bioc::fastq::*

my source = fastq_text "@a/1 desc\nA\nC\n+a/1\n!\n~"
my rows = source.read_fastq
std::io::console::print rows[0].format_fastq
```

```text
@a/1 desc
AC
+a/1
!~
```

通常の FASTQ は標準ビルドで読める。gzip と SRA を直接読む場合は、リポジトリの
ルートで `read-streams` を有効にする。ローカル SRA には
[NCBI SRA Toolkit の fasterq-dump](https://github.com/ncbi/sra-tools/wiki/HowTo%3A-fasterq-dump)
も必要になる。実行時に `PATH` 上のツールを使う。

```sh
cargo build --release --locked -p yu-core --features read-streams --bin yulang
cli="${CARGO_TARGET_DIR:-target}/release/yulang"
```

手元のファイルがない場合は、次の例で 1 ペアを作って変換できる。
シェルの `gzip` はサンプルの作成にだけ使う。SRA Toolkit は不要。

```sh
dir=$(mktemp -d)
printf '@x/1\nN\nN\n+\n@+\n@x/2\nN\n+\n!' | gzip > "$dir/demo.fq.gz"
python3 tools/bioc/to_fastq.py --cli "$cli" "$dir/demo.fq.gz" "$dir/demo.fq"
"$cli" run examples/bioc/fastq/count_pairs.yu -- "$dir/demo.fq"
```

結果の `(1, 2, 1)` はペア数、1 番目の総文字数、2 番目の総文字数。
変換した `demo.fq` では、1 番目の配列が 1 行の `NN` になり、品質文字は `@+` のまま残る。
手元にローカル SRA や圧縮済み FASTQ がある場合は、次のように入力と出力を指定する。

```sh
python3 tools/bioc/to_fastq.py --cli "$cli" sample.sra from_sra.fastq
python3 tools/bioc/to_fastq.py --cli "$cli" sample.fastq.gz expanded.fastq
```

[変換用のスクリプト](../../tools/bioc/to_fastq.py)が
[Yulang の変換例](fastq/to_fastq.yu)を起動する。Python 側の依存は標準ライブラリのみ。
出力先と同じファイルシステム内で一時ファイルに書き、成功時だけ新しい名前でリンクする。
既存ファイルを置き換えない。ハードリンクに対応した出力先が必要になる。

直接標準出力へ送る場合は次のように実行する。拡張子 `.sra`・`.SRA` で SRA、
`.gz`・`.GZ` で gzip、それ以外で通常の FASTQ を選ぶ。
末尾の破損や外部ツールの異常終了が判明する前に一部が出力されることがある。
パイプを使う場合は変換側の終了コードも検査する。

```sh
"$cli" run examples/bioc/fastq/to_fastq.yu -- sample.fastq.gz
```

## 複数ファイルの件数と長さを HDF5 に保存する

[集計例](fastq/lengths_h5.yu)は 1 件ずつ読み、入力ファイルごとに 1 列を
[HDF5 の表](hdf5.md#yulang-で直接読み書きする)に書く。中間の FASTQ は不要。
出力先には新しい名前を指定する。その後の引数はそのまま列名になるので重複させない。

```sh
cargo build --release --locked -p yu-core --features hdf5,read-streams --bin yulang
cli="${CARGO_TARGET_DIR:-target}/release/yulang"
"$cli" run examples/bioc/fastq/lengths_h5.yu -- lengths.h5 reads.fastq second.fastq.gz archive.sra
```

`/matrix` の 3 行は順に件数 `reads`、配列の総文字数 `total_length`、最長の配列の
文字数 `max_length`。ペアの両端はそれぞれ 1 件と数え、空の入力では順に 0、0、R の
`NA` とする。総文字数が 2⁵³ を超えると整数の精度を保証できないため中止する。
全入力の終端を確認した後にだけ `save_h5` を呼ぶので、途中で入力が壊れていた場合に
集計途中のファイルは残らない。

## ホストと入力の寿命

- `std::io::read_stream::gzip` は連結された gzip メンバーも順に展開する。
  `std::io::read_stream::sra` はローカルの通常ファイルを絶対パスで渡す。
  アクセッションや URL を検索する機能はない。
- SRA は `--split-spot --include-technical --stdout` を指定し、複数のリードを
  一つの出力に並べる。名前は `@$sn/$ri`、区切りは `+` と指定する。
  この変換によってアーカイブに存在しない元の名前や品質情報を復元することはできない。
  一時ディレクトリにツール用の作業領域も必要になる。
- `read_stream::read id` は UTF-8 の断片を返す。展開や変換の終了を確認できたときにだけ
  空文字列が返る。`read_stream::close id` は入力を解放する。
  途中で閉じた場合は残りのデータの検査を行わない。実行終了時は開いたままの入力も閉じる。
- 通常ビルドと Wasm でも文字列の変換や `catch` で用意した入力は使える。
  [ホスト効果の仕様](../../spec/08-errors-std.md) と
  [人工データによる照合](../../tools/bioc/compare_fastq.py)も参照。
