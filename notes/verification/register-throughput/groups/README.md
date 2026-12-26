# 30 万行のファイル読み込みとグループ別集計

[既存の Yulang プログラム](../../../../examples/16_grouped_file.yu)で、完結した行をまとめて処理する経路を測った。
起動後の中央値は 784.57 ms から 44.21 ms に短縮した。
同じ入力で Polars と R data.table は約 22–23 ms、Rust は約 11 ms。
Julia と Yulang は測定範囲が重なり、安定した順位を決められない。
起動から測ると Julia の初回コンパイルや Python・R のライブラリ初期化なども含むため、二つの測り方を分けた。

その後、[十進整数 2 列をまとめて処理する変更と再測定](decimal.md)で、起動後の中央値は 13.15 ms になった。
再測定ではマシン負荷などの条件が異なるため、速度比は各記録内の新旧比較を参照する。

[文字列キーと小数 2 列の売上集計](mixed/README.md)では、6 万行の起動後の中央値が 8.99 秒から 1.02 秒に短縮した。
さらに[セルの範囲を共有し、添字ごとの加算をまとめた再測定](mixed/views.md)では、492.604 ms から 27.690 ms に短縮した。
店舗別の数量や売上を求める別の課題で、整数 2 列の時間とは直接比較できない。

## 起動から終了まで

Yulang の変更前と変更後の速度比は実経過時間で 10.35 倍、CPU 時間で 10.38 倍。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) | 最大常駐メモリ (MiB) |
| --- | ---: | ---: | ---: |
| Yulang 変更前 | 944.15（778.29–978.34） | 938.02（776.81–966.38） | 22.16（19.86–25.75） |
| Yulang 変更後 | 91.24（76.69–99.52） | 90.34（76.22–98.79） | 19.47（19.26–23.88） |
| Rust | 16.13（15.39–16.27） | 15.70（14.90–15.87） | 4.50（4.49–4.55） |
| Polars | 424.81（386.26–472.08） | 403.64（382.17–468.44） | 82.16（82.07–82.21） |
| DuckDB | 314.59（281.53–329.59） | 309.60（273.53–319.14） | 81.38（79.42–81.39） |
| R data.table | 444.22（418.38–454.51） | 419.88（407.47–452.84） | 80.20（80.08–80.34） |
| Julia | 580.73（555.43–581.92） | 578.48（555.02–580.60） | 226.50（226.48–226.61） |

## 起動後、ファイルを読み直して全結果を整形するまで

Yulang の変更前と変更後の速度比は実経過時間で 17.75 倍、CPU 時間で 17.75 倍。

| 処理系 | 実経過時間 (ms) | CPU 時間 (ms) |
| --- | ---: | ---: |
| Yulang 変更前 | 784.57（778.30–841.39） | 784.54（777.96–836.22） |
| Yulang 変更後 | 44.21（36.20–49.01） | 44.19（36.21–49.02） |
| Rust | 11.10（10.06–11.62） | 11.11（10.06–11.53） |
| Polars | 22.50（21.96–23.77） | 22.37（21.85–23.64） |
| DuckDB | 77.00（75.41–83.52） | 73.95（71.44–79.41） |
| R data.table | 23.00（21.00–24.00） | 24.00（22.00–24.00） |
| Julia | 48.82（47.75–52.89） | 48.82（47.75–52.78） |

入力は 2,633,403 バイト。条件を満たした 149,704 行の合計は 1,121,763,389。
全 56 試行で 1,000 グループ分の出力と全体の件数・合計が一致した。

## 比較する仕事

[16_grouped_file.yu](../../../../examples/16_grouped_file.yu) はそのまま使う。
見出しと引用符のない十進整数 2 列を読み、右列が 5,000 以上の行について、左列のキーごとに件数と右列の和を求める。
キーの昇順に出力し、最後に全体の件数と和も出力する。入力は Python 3.14.4 の `Random(16001)` で
行ごとに `randrange(1000)` と `randrange(10000)` を順に生成した 300,000 行。
[比較スクリプト](compare.py) は同じファイルを別途 `csv.reader` で読み、
予熱を含めて毎回、全グループと全体の合計を末尾の改行まで照合する。合計はグループ集計と独立に求める。

- [Polars と DuckDB](groups.py) は Python 経由。Polars は eager 読み込み後に絞り込みと group_by。
  DuckDB は毎回接続し、CSV の読み込みから並べ替えまでを SQL で行う。
- [R data.table](groups.R) は fread とキー別集計。今回の範囲は R の整数でも収まる。
- [Julia](groups.jl) は eachline と整数配列、[Rust](groups.rs) はファイル全体と固定長配列を使う。
  Yulang は 64 KiB を目安にファイルを読み進め、更新可能なリストを使う。
- 計算量はこの入力でいずれも行数に対して線形。出力するキーは最大 1,000。
  他言語側には同じ正常入力だけを与え、Yulang の任意精度整数やエラー処理までは要求しない。
  一つのサイズ、一つのプログラムについての比較に限る。

## 実行器と核の対応

[ファイルの分割読込み](../../../../spec/08-errors-std.md)と
[標準ライブラリ](../../../../lib/std/io/file.yu)の呼び出し順を維持する。
[行の実行](../../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines.rs)は
`Reduce` から、位置 0 の完結行のブロックに限り入る。16 行未満、トレース実行、未完の断片は通常の経路に残す。
[LineWalk](../../../../lean/Yulang/LineWalk.lean) の `advance` と `last_line` に沿い、
LF を含む行を借用する。前のブロックから続く先頭行は既存の結合結果を借り、最後の断片は空でも元の処理で 1 回渡す。

[コールバックの検査](../../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines/lower.rs)は
分岐を含めて最大 160 命令、補助関数の呼び出しは深さ 8 まで。ブロックごとに現在の環境と状態の位置を解決する。
厳格で深さの加算がない通常の呼び出しだけを対象にし、二段の適用の途中で作る関数は直後の適用に限定する。
`RegisterCalls.checks_crossing` の前提に対応して、引数と最終結果を保護の通過で変化しない値に限る。
効果の送信や中断を起こす命令には進まない。コールバックそのものは元のレジスタに保つ。

実行中は区切りの前後や空白除去後の文字列を借り、通常実行と同じ書記素境界の判定と十進変換を使う。
整数 1 個または 2 個の累積値をレジスタに保持する。状態の更新は非可動の平坦なリスト内の整数の組に限り、
1 行に 1 回まで、以後の新しい状態読み出しは禁止する。更新後に相当する算術も含めてすべて成功してから
リストと組の共有をそれぞれ確認し、必要な場合だけ複製する。これにより通常の成功経路で行や組を毎回作らずに済む。

[RegisterCalls](../../../../lean/Yulang/RegisterCalls.lean) の `reduce_checked` と
[RegisterLoops](../../../../lean/Yulang/RegisterLoops.lean) の `resume` でいう状態には集計表も含めて考える。
変換失敗、範囲外、オーバーフローなどでは成功済みの行数と累積値を戻し、未確定の行から通常の `Step` を続ける。
これらの補題は成功した一歩の一致が前提。Rust による命令選択や状態の更新がその前提を満たすことは未証明。
Lean の変更と公理監査は行っていない。

## 再現手順

2026-12-26。WSL2 Linux 6.18.58.1、Core i7-12700、論理 CPU 8 に固定。
rustc 1.100.1、Yulang の release ビルドは syntax と mimalloc を使用、JIT 無効、`YULANG_CACHE=off`。
Python 3.14.4、Polars 2.2.0、DuckDB 2.0.1、R 4.5.2、data.table 1.17.0、Julia 1.13.5。
比較対象のライブラリは 1 スレッドに設定した。マシンは共用で CPU の占有は行っていない。

変更前は `9fa103578f`、変更後は同じ版に今回の実行器の差分のみを適用したもの。
並行する CLI、標準ライブラリ、依存関係の変更は計測に含めない。
再現するには `9fa103578f` の作業ツリーを 2 つ用意する。
今回の変更と計測コードが入った版のリポジトリルートで次の差分を作り、
変更後に使うツリーだけに適用する。`candidate` はそのツリーのルートを指す。

```sh
src=crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lines.rs
impl=$(git log -1 --diff-filter=A --format=%H -- "$src")
git diff "$impl^" "$impl" -- crates/yu-core | git -C "$candidate" apply
```

各作業ツリーで別々の Cargo 出力先を指定して次の 2 コマンドを実行する。

```sh
cargo build --release --locked -p yu-core --features syntax --lib --bin yulang
cargo build --release --locked -p yu-syntax --lib
```

以下は計測コードが入った版のリポジトリルートから実行する。
`before` と `after` は各出力先の `release/yulang` へのパス。
Linux で実行し、Python は Polars と DuckDB を導入した環境を使う。
Julia が複数ある場合は `--julia` で実行ファイルを指定できる。

```sh
d=notes/verification/register-throughput/groups
python3 -B "$d/compare.py" "$before" "$after" --cpu 8 --rows 300000 --pairs 3 > cli.jsonl
python3 -B "$d/compare.py" "$before" "$after" --cpu 8 --rows 300000 --pairs 3 --resident > resident.jsonl
python3 -B "$d/compare.py" "$before" "$after" --cpu 8 --rows 300000 --pairs 3 --only before after rust --rss > rss.jsonl
python3 -B "$d/verify.py" "$before" "$after"
python3 -B "$d/../verify.py" "$before" "$after"
```

- [新規プロセス](cli.jsonl) は毎回起動から終了までを測る。
  ファイルを開く前の初期化、ソースの解析やコンパイル、ライブラリの読み込み、結果の出力を含む。
  標準出力は一時ファイルへ送る。CPU 時間と最初の最大常駐メモリは Linux の `wait4` の値。
  予熱、逆順、正順、逆順に実行する。OS のファイルキャッシュは消去しない。
- 旧版と新版の Yulang と Rust の最大常駐メモリが予熱も含めて毎回ちょうど 23,024 KiB になった。
  起動元の Python のメモリが含まれる可能性があるので、この 3 対象のメモリだけは
  [GNU time 経由の再測定](rss.jsonl)の値を掲載した。小さいプロセスから起動し、同じ全出力検査を行った。
  新旧の範囲は重なっており、メモリ削減の大きさは確定できない。
- [起動済み](resident.jsonl) は処理系ごとにプロセスを一つ使い、同じ順番で 4 回連続して実行する。
  [Yulang と Rust の呼び出し](resident.rs)では Yulang のソースを一度だけコンパイルし、
  各回は初期状態から実行する。全処理系でファイルの読み直し、集計、並べ替えまたはキー順の走査、
  メモリ上への全結果の整形までを測る。検算は計時の外。R は `proc.time()` のミリ秒単位の値を使用する。
- 各表は予熱 `sample=0` を除いた 3 回の中央値（最小–最大）。時間は ms、最大常駐メモリは MiB。
  速度比は変更前と変更後の各中央値から計算した。起動の影響、メモリ管理やスケジューリングの差を含む。
  初回起動の分離にプロセスを分けるため、依頼者の許可の下で通常の 8 プロセスを超えて計測した。
  新規プロセスの比較は 29 プロセスで 14 秒、起動済みは 8 プロセスで 22 秒、
  メモリ再測定は 25 プロセスで 6 秒。合計 62 プロセス、約 42 秒。
  各回の親 Python と GNU time を含め、ビルドと計時外の検証はプロセス数から除く。
  秒数は比較スクリプトの起動から終了までで、入力の準備と計測用プログラムのコンパイルを含む。

## 正しさの検査

- 当時（`69cda56664`）の[境界の検査](verify.py) 34 件で両リリース版の標準出力、標準エラー、終了コードが期待値と一致。
  UTF-8、CRLF と 64 KiB の境界、末尾の改行がないファイル、複数ブロックにまたがる長い行、
  巨大な整数、表の更新後に全体の和だけが大きくなる場合、保存済みの表、エラーの順序を含む。
  28 件は元のプログラム、6 件は区切り文字や状態の扱いなどを変えた一時プログラム。
- [既存の差分検査](../verify.py) で固定 610 件と現行 60 件の型検査、現行 60 件の実行結果が一致。
  固定集合には両版で同じ診断を返す 293 件を含む。
- 下記の単体検査 5 件が成功。出力に加え、整数の拡張や変換失敗の前に何行をまとめて処理したかも検査する。
  計測対象の版で統合テスト 642 件と Wasm 向けの検査が成功。公開時は並行して進んだ main に載せ直し、
  実行器の差分が一致することを確認した。全テストと JIT 専用の検査は今回の対象外。

```sh
cargo test --locked -p yu-core --features syntax --lib -- borrowed_block_rows fields::tests machine::lines --test-threads=2
cargo test --locked -p yu-core --features syntax --test cps_runtime --test cli_cps --test script_file --test script_file_at --test script_file_chunks --test script_text --no-fail-fast -- --test-threads=2
cargo check --locked -p yu-playground --target wasm32-unknown-unknown
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```
