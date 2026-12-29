# 文字列キーと小数 2 列を含む 6 万行の売上集計

[ファイルの検査と小数の変換を変更した比較](plain.md)では、5 処理系で 15 周した実経過時間の中央値が
Yulang 変更前 3.760 ms、変更後 3.504 ms、Rust 6.820 ms、Polars 11.196 ms、R data.table 20 ms だった。
Yulang の新旧だけで 63 周した中央値は 5.185 ms から 4.911 ms になり、変更後に 4 ms を切ったのは 2 周だった。

[店舗名の番号付けを変更した比較](keys.md)では、5 処理系で 15 周した実経過時間の中央値が
Yulang 変更前 5.303 ms、変更後 4.886 ms、Rust 8.513 ms、Polars 13.369 ms、R data.table 22 ms だった。
新旧の Yulang だけで 63 周した中央値は 5.196 ms から 4.342 ms になり、変更後は 59 周で 5 ms を切った。

[短い数値を 4 個ずつ変換した比較](batch.md)では、5 処理系で 15 周した実経過時間の中央値が
Yulang 変更前 7.003 ms、変更後 7.461 ms、Rust 10.367 ms、Polars 17.034 ms、R data.table 32 ms だった。
Yulang の新旧だけで追加した 63 周の中央値は 6.564 ms から 5.933 ms になり、変更後は 34 周で 6 ms を切った。
メモリ確保と再確保の合計は 5,249 回から 3,249 回に減った。

[ファイルと数値列の読み取りを変更した比較](scan.md)では 15 回の実経過時間の中央値が Yulang 7.780 ms、Rust 10.307 ms、
Polars 18.440 ms、R data.table 31 ms だった。Yulang は 6.422〜9.570 ms で、全 15 回が 10 ms 未満だった。
確保と再確保で要求したバイト数の合計が 31.3% 減った。

[集計と表示を変更した比較](fill.md)では、初回と追加を合わせた 18 回の実経過時間の中央値が
Yulang 9.617 ms、Rust 11.052 ms、Polars 22.887 ms、R data.table 31.5 ms だった。
Yulang は 10 回で 10 ms を切り、最長は 136.700 ms だった。メモリの確保と再確保の回数が 58.5% 減った。

[表の位置情報と十進変換を変更したときの比較](compact.md)では、同じ 6 万行で Yulang が 12.260 ms、Rust が 9.672 ms、
Polars が 17.273 ms、R data.table が 30 ms だった。起動後にファイルを開いてから全店舗の出力を整形するまでを測った。

[表の読み取りを変更したときの計測](views.md)では行やセルのリスト生成と添字ごとの更新を減らし、
同じ集計で 492.604 ms から 27.690 ms に短縮した。速度比はそれぞれの記録内で比較する。

## 初回の比較

店舗別の件数・数量・売上を出すまでの実経過時間が **8.99 秒から 1.02 秒** に短縮した。
予熱後の中央値で **8.78 倍**、CPU 時間で **8.64 倍**。全 1,000 店舗の結果が一致した。
同じファイルの集計は Rust、Polars、R data.table がいずれも大幅に速い。
[十進整数 2 列の比較](../decimal.md)とは表の構築、キーの型、集計内容、入力サイズが異なる。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 8987.973（8742.884–9336.932） | 8076.038（7727.145–8149.841） |
| Yulang 変更後 | 1023.787（966.976–1129.086） | 934.959（915.197–959.786） |
| Rust | 9.111（8.388–9.845） | 9.115（8.395–9.851） |
| Polars | 37.363（27.897–40.440） | 17.681（17.240–17.786） |
| R data.table | 29（27–38） | 28（26–33） |

[実測値](samples.jsonl)のうち、各処理系の予熱 1 回を除く 3 回の中央値（最小–最大）。
速度比には丸める前の値を使用した。表の順に各プロセスで 4 回連続して実行し、毎回
1,361,078 バイトのファイルを読み直して全出力をメモリ上に整形するまでを計時した。
起動、コンパイル、検算を除く。Yulang は全試行で `script` を選択した。
並行作業のある環境で実経過時間と CPU 時間の差が大きい試行もあり、Polars と R の実経過時間の範囲は重なる。
他の入力分布・サイズ、最大メモリ使用量、起動を含む速度は未検証。

## 比較する仕事

[集計プログラム](table.yu)は `std::io::file::read_text` でファイルを読み、
`std::stats::table::delimited`、`column`、`required_column` を使う。
`std::stats::group::factor` で店舗を最初に出た順に番号付けし、
各店舗の件数、数量の合計、単価と数量の積の合計を求める。行の順序と演算の順序を保つ。

[入力生成と比較](compare.py)は Python の `Random(16002)` を使用。見出しは `shop,price,units`。
店舗名は `shop-0000` から `shop-0999` まで、単価は −500〜500 を 1/4 刻み、
数量は 0〜30 を 1/8 刻みで選ぶ。CSV を別途 `csv.DictReader` で読み直し、十進数から
整数に変換して数量は 1/8、売上は 1/32 を単位として合計する。この範囲では二進浮動小数点でも
丸め誤差が生じない。計時後に、全店舗の出力を改行まで含めて毎回照合した。

- [Yulang と Rust](resident.rs) は同じ計測コードを使う。Yulang は各版、Rust は旧版のビルドにリンクしたものを使う。
  Yulang は通常のファイル実行と同じ選択処理で実行器を決め、各試行で実行状態を作り直す。
  Rust は既知の形式を前提に行を分割し、文字列を借用した辞書と配列を使う。
- [Polars](polars.py) は列型を指定して読み込み、初出順を保ってグループ化する。
  [R data.table](groups.R) は `fread` で読み、売上を列にして店舗別に集計する。
  Yulang は文字列の表を組み立ててから列を変換する。比較先には正常な同一ファイルを与え、
  Yulang と同じ診断や汎用の表の構築までは求めない。

## 実行器の変更と適用範囲

- [表の読み取り](../../../../../lib/std/stats/table.yu)では、引用符のない行を分割するときに
  [書記素境界を調べる既存の処理](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/fields.rs)
  を使い、各フィールドの前後の空白を除いてから文字列を確保する。
  区切りを含まない空白行のみを省き、タブだけのタブ区切り行などは保持する。引用符のある表は元の処理を使う。
- [十進数列](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/numbers.rs)は、
  空文字と `NA` の位置に正のゼロと欠損を表す `false` を入れる。
  符号を分離し、小数点を除いた整数が 2^53 以下で、小数部の桁数を引いた指数が −22〜22 の範囲にある
  ASCII の十進数を扱う。各値は 1,024 バイト以下、明示された指数は −1,024〜1,024 に限る。
  5^22 は 2^53 より小さく、10^22 までの倍率は binary64 で正確に表せる。
  掛け算か割り算 1 回の後に符号を適用し、負のゼロも保つ。
  この範囲を外れる値や構文を判定できない値が一つでもあると、途中の結果を破棄し、
  元の任意精度の変換を列の先頭から実行する。診断を出す順番と行番号はそこで決まる。
- [文字列キー](../../../../../lib/std/stats/group.yu)は
  [最初に見た位置で番号を割り当てる辞書](../../../../../crates/yu-core/src/recursive/branch/vm/primitive/columns/levels.rs)
  で集計用の整数列を作る。ハッシュの一致だけでは同じグループとせず、元の文字列同士を比較する。
  出力順は辞書の走査順に依存しない。空文字と `NA` はキーとしては通常の文字列である。
- 各処理は同梱プログラムの内部でのみ使用できる。通常の入力で列の変換はバイト数に比例し、
  辞書への挿入・照合は入力バイト数に対して期待線形。出力に行数分の値とマスクやコード、
  辞書に異なるキー数分の領域を使う。列の変換に失敗すると先頭からの再処理が加わる。
  表全体の保持、数値配列全般の要素更新、引用符を含む入力の高速化は今回の対象外。

[BiocFiles.encodeNames と level_codes](../../../../../lean/Yulang/BiocFiles.lean) が初出順の符号化、
[Statistics.Tables.observed](../../../../../lean/Yulang/StatisticsTables.lean) が欠損マスク、
[FieldBoundary](../../../../../lean/Yulang/FieldBoundary.lean) が区切りの扱いに対応する。
Rust の辞書、十進字句の判定、binary64 の丸めとこれらの前提との対応は未証明。
Lean の変更や公理監査は行っていない。

## 残るコスト

同じ入力で CLI の処理を各版 1 回ずつ調べた。変更前の数値列では一つの要素の更新でも
配列全体を複製する経路があった。列をまとめて変換できると、この反復更新を省ける。
`__memmove_avx_unaligned_erms` は変更前の 6,419 サンプル中 2,391（37.25%）から
変更後の 895 中 21（2.35%）になった。変更後はリストの破棄が 91（10.17%）、
`run_session` 自体が 79（8.83%）。表や行のリストの生成と寿命が次に調べる候補である。

初回の調査には[前回の整数列の比較](../decimal.md)の変更後バイナリを使用した。
上表の比較元は今回改めてビルドした。プロファイルは起動を含むサンプルの分布であり、
各変更単独の短縮時間は分からない。`perf` は `/proc/schedstat` の読み込みを警告したが、
両方の `cpu-clock:u` の記録でサンプル損失は 0 件だった。

```sh
YULANG_CACHE=off perf record -o "$data" -e cpu-clock:u -F 1000 -- \
  taskset -c 8 "$binary" run "$h/table.yu" -- "$input"
perf report -i "$data" --stdio --no-children -n
```

## 再現手順

2026-12-26、WSL2 Linux 6.18.58.1、Core i7-12700 の論理 CPU 8 を使用。
rustc 1.100.1、Python 3.14.4、Polars 2.2.0、R 4.5.2、data.table 1.17.0。
Yulang は release、syntax と mimalloc が有効、JIT は無効、`YULANG_CACHE=off`。
比較用のスクリプトで各処理系を同じ論理 CPU に固定し、ライブラリの並列数を 1 に設定した。

比較元は `9b77cd86af`。比較先は同じ版に実行器と同梱ライブラリの差分を加えたもの。
この版の作業ツリーを二つ用意し、変更を加える方の場所を `candidate` に指定する。
記録のある版のリポジトリルートで次を実行する。

```sh
src=crates/yu-core/src/recursive/branch/vm/primitive/columns.rs
impl=$(git log -1 --format=%H --diff-filter=A -- "$src")
git diff "$impl~5" "$impl" -- crates/yu-core/src lib/std | git -C "$candidate" apply
```

それぞれのツリーで別々の空の `CARGO_TARGET_DIR` を設定してビルドする。

```sh
cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
cargo build --release --locked -p yu-syntax --lib
```

`before` と `after` は各ビルド先の `release/yulang` へのパス。
Polars と R data.table を使える環境で、記録のある版のリポジトリルートから実行する。
`--check` の追加で計時せず各 1 回の出力照合だけを行える。
プロファイルの入力は `compare.py` の `prepare(path, 60000, 16002)` で生成できる。

```sh
h=notes/verification/register-throughput/groups/mixed
python -B "$h/compare.py" "$before" "$after" --cpu 8 --rows 60000 --seed 16002 > samples.jsonl
```

計時は比較スクリプトと 5 プロセスで 75 秒。前後のプロファイル各 1 回は
`perf record`、`taskset` 経由の実行、`perf report` で計約 10 秒。
処理系ごとに独立したプロセスと前後の調査を使うため、承認済みの拡大枠で計 12 起動、約 85 秒を使用した。
ビルドと計時を伴わない検査は別に行った。

## 正しさの検査

比較用の新旧 CLI で[混在列の検査](verify.py) 41 件、[整数列の検査](../verify.py) 49 件が一致。
混在列には 225 個を一つの列にした丸めの照合、負のゼロ、欠損、列の途中からの従来処理への切り替え、
引用符、結合文字、異常な表の診断、内部処理を利用者から直接呼べないことを含む。
型付きの表の Python との比較も 192 件通過した。
[固定入力と実行例](../../verify.py)は終了状態・標準出力・標準エラーを新旧で照合した。
`check --types-full` の固定 610 件は成功 317、診断あり 293。現行例 60 件は型検査と実行がすべて成功した。

```sh
export YULANG_CACHE=off
python3 -B "$h/verify.py" "$before" "$after"
python3 -B tools/stats/check_dataframe.py "$after"
python3 -B "$h/../verify.py" "$before" "$after"
python3 -B "$h/../../verify.py" "$before" "$after"
```

計測に使った実装とそのテストを含むツリーで、単体 10 件、`cps_runtime` 452 件、
`cli_cps` 77 件、`script_text` 46 件、`script_stats` の関連 104 件が通過。
単体検査は仮数 6 通りと指数 45 通りで従来の整数・有理数からの変換とビット列を照合した。
追加した実行器の検査 2 件は、当初 `use` に非対応の実験用コンパイラに渡して失敗した。
期待値を保ち、CLI と同じ `RunInput::standard` で両実行器の選択と出力を確認するように直した。

```sh
cargo test --locked -p yu-core --features syntax --lib -- primitive::columns primitive::fields lists::replace --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_text --test cli_cps --no-fail-fast -- --test-threads=2
cargo test --locked -p yu-core --features syntax --test script_stats --test cps_runtime --test script_text --test cli_cps --no-fail-fast -- \
  fields:: first_seen_codes numeric_fields streaming_groups missing_columns csv_ repeated_row_indices factor features:: \
  bioc_storage:: dataframe:: pairs:: table group standard:: linked:: private_ \
  rejects_invalid_inputs_before_recycling_or_dropping_observations --test-threads=2
```

最後のコマンドは初回の絞り込みで、上記の失敗を含む。`script_stats` はこの実行での結果で、
残る 3 ターゲットは修正後の全件再実行の結果を記載した。

並行して入った構文解析の変更 `7778212127` を含む公開用の版でも、次の検査が通過した。
`fields::` は追加分を含む 11 件。Wasm はコンパイルの検査のみ。
その後の `db8e430bb7` は `notes/ideas/` と `notes/plan/` のみの変更で、
取り込み後に実装と検査の差分が変わっていないことを照合した。公開用の版での再計時は行っていない。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo test --locked -p yu-core --features syntax --test cps_runtime -- fields:: --test-threads=2
```
