# Hi-C の接触表を読む

`std::bioc::pairs` は、すでに両端の位置が入っているテキストの `.pairs` と `.pairs.gz` を扱う。
データは接触を記録した表であり、各点の三次元座標を含むとは限らない。
リードそのものの入力や、交互に並ぶペアの読み取りについては [FASTQ と SRA](fastq.md) を参照。

## 小さな表と列の意味

`parse_pairs` はヘッダーと行を持つ `pairs_table` を返す。
`records` は `array contact_pair`。各行は先頭 7 列と、それ以降を順に収めた `extra` を持つ。
この例の位置は入力どおり 1 から数える。配列の添字は 0 から数える。

```yulang
use std::bioc::pairs::*

my header = "## pairs format v1.0\n#chromsize: ax 12\n#chromsize: bx 18\n"
my columns = "#columns: readID chr1 pos1 chr2 pos2 strand1 strand2 label\n"
my rows = "r1\tax\t1\tbx\t18\t+\t-\ta b\nr2\t!\t0\tax\t4\t-\t.\tv\n"
my data = parse_pairs (header+columns+rows)
say: (data.header.chromosomes,data.header.lengths)
my first = data.records[0]
say: (first.read_id,first.chrom1,first.pos1,first.chrom2,first.pos2,first.extra)
say data.records[1].mapped_pair
```

```text
([ax, bx], [12, 18])
(r1, ax, 1, bx, 18, [a b])
false
```

- `pairs_header` の `lines` には元のヘッダーを改行なしで保持する。
  `columns` は元の列名、`chromosomes` と `lengths` は宣言順の名前と長さ。
- [4DN の仕様](https://github.com/4dn-dcic/pairix/blob/master/pairs_format_specification.md)
  にある `v1.0` は `#chromsize:` と `#columns:` を必要とする。
  [pairtools のヘッダー生成](https://github.com/open2c/pairtools/blob/master/pairtools/lib/headerops.py)
  で使われる `v1.0.0` は、長さの宣言をすべて省略することもできる。
  後者で長さの情報がない場合、位置の上限と染色体名の照合は行わない。
- 列名は `readID` または `read_id`、`chr1` と `chr2` または `chrom1` と `chrom2` を受け付ける。
  3、5、6、7 列目は順に `pos1`、`pos2`、`strand1`、`strand2`。
  データ行はタブ区切り。列数、名前の重複、宣言された長さ、位置、向きの記号を検査する。
- [pairtools の形式](https://pairtools.readthedocs.io/en/latest/formats.html)に従い、
  名前 `!`、位置 `0`、向き `-` の組は位置が未確定の端として保持する。
  `mapped_pair` は両端に位置がある場合だけ `true` を返す。
- 行の順序、両端の順序、重複した行と追加列を維持する。`#sorted:` や `#shape:` の
  宣言と全行との照合、集計による重複除去、索引ファイルの作成は行わない。

位置のない端も元の行に対応させたい場合は、`map` で `opt int` を並べるとよい。
次の例では 2 行目の左端が未確定で、右端の位置は 4 のままである。

```yulang
use std::bioc::pairs::*

my header = "## pairs format v1.0.0\n#columns: readID chrom1 pos1 chrom2 pos2 strand1 strand2\n"
my rows = "a\tax\t10\tbx\t55\t+\t-\nb\t!\t0\tax\t4\t-\t+\n"
my data = parse_pairs (header+rows)
my left = data.records.map: \r -> if r.pos1 > 0: just r.pos1 else: nil
my right = data.records.map: \r -> if r.pos2 > 0: just r.pos2 else: nil
say: (left,right)
say: (left[1],right[1])
```

```text
([just 10, nil], [just 55, just 4])
(nil, just 4)
```

## 大きな表を順に処理する

`PairsSource` の `fold_pairs` は、状態、0 始まりの行番号、各行をコールバックに渡す。
結果には `header`、行数 `rows`、最終状態 `state` がある。行がない場合もヘッダーは検査する。
`read_pairs` は全行を配列に取り込む。

```yulang
use std::bioc::pairs::*

my header = "## pairs format v1.0.0\n#columns: readID chrom1 pos1 chrom2 pos2 strand1 strand2\n"
my rows = "a\tax\t10\tbx\t55\t+\t-\nb\t!\t0\tax\t3\t-\t+\n"
my source = pairs_text (header+rows)
my count n i (r:contact_pair) = if r.mapped_pair: n+1 else: n
my result = source.fold_pairs 0 count
say: (result.rows,result.state)
```

```text
(2, 1)
```

| 入力 | コンストラクタ | 型 |
| --- | --- | --- |
| 文字列 | `pairs_text text` | `pairs_string` |
| 通常のファイル | `pairs_file path` | `pairs_path` |
| gzip | `gzip_pairs path` | `pairs_archive` |

`path` は `std::text::path::path` 型。通常ファイルには標準の `file` を使う。
gzip のみを読む場合も [`read-streams` を有効にする](fastq.md#通常の-fastq-に変換する)。
SRA Toolkit は不要である。

```sh
cargo build --release --locked -p yu-core --features read-streams --bin yulang
cli="${CARGO_TARGET_DIR:-target}/release/yulang"
"$cli" run examples/bioc/pairs/count.yu -- sample.pairs.gz
python3 tools/bioc/to_pairs.py --cli "$cli" sample.pairs.gz expanded.pairs
```

[集計例](pairs/count.yu)は総行数、両端に位置がある行数、宣言された名前を出力する。
[書き出し例](pairs/to_pairs.yu)は `print_pairs` で入力の各行を検査し、改行を LF にそろえて出力する。
[保存用のスクリプト](../../tools/bioc/to_pairs.py)は、圧縮データの終端まで検査してから新規ファイルを作る。
異常終了時に標準出力に残り得る途中のデータは保存しない。
