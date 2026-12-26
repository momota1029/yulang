# コンパイル済みスクリプトの VM 比較

[計測器](worker.rs) は `Prelude::compile_script` を各入力に一度だけ適用する。
既定の計測区間は 512 回の `Script::run`、結果文字列の取り出し、期待値の照合である。
呼び出し深さの予算は 65536。各組で標準出力が空であることも確かめる。
起動、コンパイル、型推論、通信は計測区間に含めない。

## 一つの入力をコンパイルと VM 実行に分けて測る

[計測器](pipeline.py)に比較する二つの release ディレクトリ、Yulang の入力ファイルと
期待する標準出力のファイルを渡す。Linux と Python 3.10 以上を使い、`--cpu` には利用可能な
論理 CPU 番号を指定する。両版とも `cargo build --locked --release -p yu-core --features syntax,pdf --lib`
で用意する。CLI と同じアロケータを選ぶため、各ディレクトリには対応する `mimalloc` の
rlib が一つだけあることを確かめる。

```sh
python3 -B tools/script-time/pipeline.py "$old" "$new" example.yu expected.txt --cpu 8
```

[実行側](pipeline.rs)は標準出力の改行まで照合する。標準出力に答えを表示し、外部を変更しない
非描画の例を使う。結果は JSON Lines で返り、`engine` は `script` または `registers`、
`ns` は 1 回の合計ナノ秒。`sample=0` の予熱後、先行する版を交替して 3 組を測る。
入力の読込みは計測外で、毎回ソースからコンパイルする。区間の定義と使用例は
[行列の選択と分解の比較](../../notes/verification/2026-12-23-bioc-phases.md)を参照。

ばらつきの大きい場合は `--pairs 5` で測定組数を指定できる。
コンパイル後の起動費用を分けるには `--register-runs 1024` を指定する。
この場合は[反復用の実行側](invocations.rs)が各版を一度だけコンパイルし、
同じプログラムを毎回新しい VM と出力先で実行する。`registers` 以外の入力は拒否する。
`ns` は標準出力の照合を含めた `count` 回分の合計時間で、集計は 1 回あたりの
マイクロ秒。通常の区間別測定のミリ秒と区別する。

HDF5 の範囲入出力を比べるときは、両版を `--features hdf5,pdf --lib` で用意する。
[ブロックのコピー](hdf5.py)では NumPy と h5py で 4096 行 1024 列の数値表を作り、
512 行ずつ別の表に書いて末尾を読む。出力は保存せずに閉じる。予熱 1 組と計測 3 組で、
実行側の起動以降の最大常駐量も Linux の `VmHWM` から取得する。

```sh
python3 -B tools/script-time/hdf5.py "$old" "$new" --cpu 8
```

同じビルドで疎行列の先頭 2 成分を求める場合は
`python3 -B tools/script-time/sparse_pca.py "$new" --cpu 8` を使う。
通常の QR 法と近似法を別のプロセスで交互に実行し、各寄与率を事前に求めた値と照合する。
[入力と測定結果](../../notes/verification/2026-12-23-sparse-decompositions.md)に条件と限界を記した。

## 統計の列演算を NumPy と比べる

[12 入力の測定結果と検査の手順](../../notes/verification/2026-12-23-statistics-throughput/README.md)
では、列を作る時間を含めた実行と用意済みの列の集計を分け、通常版と JIT 版を比較した。

```sh
python3 -B tools/script-time/summaries.py "$old" "$new" --jit "$native" --cpu 8
```

[列演算の計測器](summaries.py) は Linux 上で 20 万件の入力を毎回生成する。
Yulang は読み込みとコンパイルを済ませ、毎回新しい VM で実行する。
機械語の生成、出力と期待値の照合も実行時間に含む。
NumPy は読み込みを済ませ、返された数値を計測直後に照合する。
式から配列を作る場合と、連番用の配列を上書きする場合を分ける。
等間隔の重みは両方とも同じ連番から生成し、先頭 5 万件をゼロにする。
各入力で予熱 1 回の後に順序を交替して 3 組を測る。`--pairs 5` で 5 組に変更できる。
共有環境での短い集計のばらつきを調べる場合は、`summaries.py` で
`--pairs 15` も指定できる。同じワーカーで 15 組の生の測定値を出力する。

第 2 引数と `--jit` は省略できる。`--case` で入力を繰り返し指定できる。
指定しないと、等間隔の列と逆数の列の平均（`average`、`reciprocal`）、
母分散（`variance`）、内積（等間隔の列の `dot` と逆数の列の `mixed_dot`）、母共分散（`covariance`）、
重み付き平均と重み付き母分散（`weighted`、`wvar`）、
両方の列に値がある行の選択（`pairs`）を測る。さらに
`permuted_average`、`permuted_dot`、`permuted_pairs` では
整数の余りを使い、周期 16,381 と 8,191 の異なる順列から値と重みを生成する。
行の選択は値が正で重みが 401 未満のときに限る。行を選ぶ 2 例では、
選択後の行数と最初の値、最後の重みを照合する。
Yulang の期待値は `0ce3198da6` の出力で固定し、全バイトを比較する。
`--r` を加えると [R の比較用プログラム](summaries.R) も一つの起動済みセッションで実行する。
追加のパッケージは使わず、平均は `mean`、重み付き平均は `weighted.mean`、内積は
`crossprod`、母分散と母共分散は `var` と `cov` を母数に合わせて換算する。
R は `Sys.time()` を使い、プロセス間の送受信を計測から除く。
NumPy と R の `average`、`pairs`、`permuted_*` は数値の一致、ほかは相対誤差 2 × 10⁻¹⁴ 以内を要求する。
加算順や丸めの違いがあるため、この許容範囲は一般的な誤差上限を意味しない。

`--prepared` を加えると、各処理系で列とマスクを生成し終えてから計測する。
Yulang では集計の前後に目印を 1 行ずつ出力し、ホストへの書き込みの間を単調時計で測る。
目印の間に集計用の機械語を生成した場合は、その時間も含む。
目印と結果は計測後に照合する。行の選択では各処理系で選択結果を保持して
計測を止め、行数と先頭・末尾の値を取り出す。NumPy の 2 通りは、重み付き母分散を除いて
この区間の計算が同じで、入力の作り方とメモリ配置に違いがある。

`--baseline-jit` に変更前の JIT ビルドも指定すると、変更前後の通常版と JIT 版を
同じ標本の中で交互に測れる。両 JIT 版で機械語を実行したことを確認する。
`--counts` は比較先の通常版と JIT 版を各入力の計測後に 1 回ずつ別の VM で観測する。
`grouped` はまとめて処理した要素数、そのうち `certified` は範囲や刻みを確認して
集計や検査を行った要素数、`native` は JIT の機械語で計算した要素数、
`streamed` は複数の累積値または単一の和を中間列なしで更新した要素数である。
`rounded` は `streamed` のうち、丸めの間隔を確認して並行に処理した要素数である。
いずれも列の生成を含む実行全体が対象になる。同じ刻みの整数倍が不規則に並ぶ列では
`certified` に数えた要素も実際に読む。観測時は分岐ごとの呼び出し回数も数えるため、
通る命令が変わる場合がある。比較先にこれらのカウンターを持たない過去の版を
使うときは `--counts` を省く。第 1 引数にはこのオプションを適用しない。

## 同じ数値計算を R と Python で比べる

[高階関数・平均・特異値の検証記録](../../notes/verification/2026-12-23-numeric-traversals/README.md)
には、読み込み後の実行、新しいプロセスの起動、検査済みイメージの再利用を分けて掲載した。

[比較側](languages.py)は上と同じ release ディレクトリと
[高階関数・遅延行列の入力](../../notes/verification/2026-12-23-bioc-callbacks/inputs.py)を使う。
NumPy と [Rscript](languages.R) を実行できる Linux 環境で、リポジトリのルートから実行する。
第 2 引数の比較先と `--jit` のビルドは省略できる。別の出力先で `syntax,pdf,jit` を
有効にしてビルドした場合は次のように指定する。

```sh
python3 -B tools/script-time/languages.py "$old" "$new" --jit "$native" --cpu 8
```

過去の版も同じ組で比較するときは `--reference "$earlier"` を加える。
全ての版が同じ入力に対して同じバイト列を出力し、レジスタ実行器を選ぶ必要がある。

入力は `--case higher`（畳み込み）、`--case mapped`（リストの生成と添字での取得）、
`--case scalar`（前の値で分岐）、`--case average`（標本平均）、
`--case wide`（直交する列の特異値）、
`--case dense`（全要素が非ゼロの行列の特異値）のうち
必要なものを複数指定できる。既定は全入力。各処理の予熱 1 回の後、順序を交替して 3 組を測る。
各組の経過時間は標準出力にナノ秒の JSON Lines、中央値と範囲は標準エラーにミリ秒で出力する。

起動、ライブラリ読込み、ソースのコンパイル、プロセス間通信を除く。
Yulang は毎回新しい VM で走り、実行中の機械語生成、出力と期待値の照合を含む。
R と Python は値が返るまでを測り、直後に照合する。高階関数は通常の関数呼び出しと
ベクトル演算を区別する。SVD は入力を毎回用意し、R と NumPy は密行列に対する
標準の分解、Yulang は遅延行列に対する逐次 QR を使う。異なる計算法で同じ特異値を
求めるまでにかかる時間を比較する。

`--jit` を指定すると、各入力の全標本を測り終えた後に、同じプログラムを
観測用の VM でもう一度実行する。標準出力を照合し、機械語で処理した要素数が
正であることを確かめる。処理件数は標準エラーに出力する。観測時だけ通る命令も
あるため、各標本の実行中に数えた値とは区別する。

`average` は 0 以上 20 万未満の各整数を 4 で割って 1,024 を引いた列を作り、
Yulang の `std::stats::mean`、Python の `statistics.fmean`、NumPy と R の
`mean` を比較する。列の生成と集計を含む。R は要素ごとに関数を呼ぶ
`vapply` とベクトル演算の両方で列を用意する。期待値 23,975.875 は
二進数で正確に表せる。

行列はともに 64,000 行 4 列とその転置を続けて解く。`wide` は各列で異なる
16,000 行だけに列番号を置き、特異値を解析値と相対誤差 3×10⁻¹¹ 以内で照合する。
`dense` は行 i、列 j とも 1 から数え、成分を `1 / (j + i / 64000)` とする。
最小の特異値は最大の約 1/68,000 で、別手法の値とは相対誤差 10⁻¹⁰ 以内で照合する。
Yulang 同士はどちらも 2 方向の全出力をバイト単位で照合する。
Yulang の行ブロックは順に 63 行と 127 行を使う。`languages.py` に
`--case wide --case dense --block-size 4096` を渡すと、行列を変えずに
両方向で同じ行数をまとめて読む費用を比べられる。

起動から終了までを比べるときは [launch.py](launch.py) に入力を一つ指定する。
Python の通常の関数は NumPy を読み込まない。R と Python のライブラリ読込み、
Yulang の入力の準備と出力を含めて親プロセスから測り、終了後に出力を照合する。

```sh
python3 -B tools/script-time/launch.py "$old" "$new" --jit "$native" --cpu 8 --case higher
```

Yulang の素のビルド名は検査結果の保存を無効にする。モジュールを使う
`average`、`wide`、`dense` では `-cached` の行も測る。その場合は
ビルドごとに一時領域を分け、予熱時に通常の `run` で作ったファイルが
続く実行で置き換わらないことを検査する。OS のファイルキャッシュは消さない。
この例は計測側 1 プロセスに加え、予熱を含めて計 28 子プロセスを起動する。
計測枠を広げるときの条件は [性能の規則](../../rules/performance.md) に従う。

## ファイルから 16 列で学習する

```sh
python3 -B tools/script-time/compare.py path/to/baseline/release target/release --fit --cpu 8
```

両ビルドとも `cargo build --locked --release -p yu-core --features syntax --lib` で用意する。
[実行側](fit.rs)は共通の[例 22](../../examples/22_variable_fit.yu)を各版で一度コンパイルする。
[比較側](compare.py)が 16 個の説明変数を持つ合成データを一時ディレクトリに作り、
各組で訓練 1,536 行の反復学習と 96 行の評価を 1 回実行する。計測にファイルの読込み、
数値の変換、係数推定、評価、出力のバッファへの書込みを含める。計測外で出力が
毎回同じであること、両版がバイト単位で一致すること、係数・評価値が既知解に合うことを検査する。
[データの構成と結果](../../notes/verification/2026-12-20-variable-fit.md)も参照。

現在の例 22 は両ビルドに `std::io::float_rows` と `qr_update` を必要とする。
追加前の比較を再現する場合は上記の検証記録の版を使う。

## 反復学習で訓練行を再利用する

[比較スクリプト](training-blocks.sh) は同じ CLI で例 22 の既定動作と `--reread` を比べる。
起動から終了までの時間とピーク RSS を GNU time で測る。予熱 1 組と計測 3 組すべてで
結果の文字列を照合し、係数・評価値も検査する。Linux の論理 CPU 番号を指定する。

```sh
cargo build --locked --release -p yu-core --features syntax --lib --bin yulang
bash tools/script-time/training-blocks.sh 8
```

[数値行の再利用の記録](../../notes/verification/2026-12-20-training-blocks.md)に
入力の作り方、測定結果、保存量の計算を示す。

## QR 更新の変更前後で学習全体を比べる

同じ [比較スクリプト](training-blocks.sh) に旧 CLI と旧スクリプトのパスも渡すと、
両版とも既定の設定で数値行を再利用する。旧版は `58363bf666` のソースから上と同じ
ビルドコマンドで用意し、`old` にそのリポジトリのルートを指定する。
比較先の CLI と例 22 には `ec88029684` を使う。現在の例は原点と尺度を変更したため、
当時の例との出力のバイト比較には使えない。

```sh
bash tools/script-time/training-blocks.sh 8 "$old/target/release/yulang" "$old/examples/22_variable_fit.yu"
```

[新旧比較の記録](../../notes/verification/2026-12-20-block-qr.md) に測定条件と結果を示す。

## 例 22 の処理ごとの時間を測る

[区間別の計測](phases.py) は上と同じ訓練 12,288 行と評価 96 行を使う。
Linux で Python 3.10 以上と `taskset` を使い、論理 CPU 番号を指定する。
`--check` は訓練 96 行で最後の短い更新を検査する。続いて 105 行で歩幅の縮小を起こし、
損失比較の走査数と行ごとの処理回数を照合する。`--compare` は両方の入力で、
数値行を保存する既定版と `--reread` 版を同一プロセスで交互に実行し、全出力を照合する。

```sh
cargo build --locked --release -p yu-core --features syntax --lib
python3 -B tools/script-time/phases.py target/release --cpu 8 --compare --check
python3 -B tools/script-time/phases.py target/release --cpu 8 --compare
```

[実行側](phases.rs) は元の例と区間の目印を挿入した例を各 1 回コンパイルし、
予熱 1 組と計測 3 組を先行側を交替して実行する。出力、既知解、区間の訪問回数、
時間の総和を照合する。標準出力は JSON Lines で、`sample` が 0 の行は予熱である。
`ns` は全体の経過ナノ秒、計測版の `phase_ns` と `visits` は区間別の経過ナノ秒と訪問回数を表す。
`storage` は `cache` または `reread`。`scans` は訓練表の読込み `csv`、数値行の取出し
`get`、重み付け `weighted`、損失比較 `loss` の全行走査数を表す。後二つは前二つの
走査の用途で、合計してはならない。原点を引く時間は `center` に分ける。
[反復の計測結果](../../notes/verification/2026-12-20-fit-revisit.md)も参照。
標準エラーに予熱を除いた中央値、範囲、割合を出す。最後の 2 行は複数区間の合計である。
[測定結果と区間の定義](../../notes/verification/2026-12-20-fit-phases.md) を参照。

## 例 22 の変更ごとの比較

[段階別の比較](fit_steps.py) は同じ訓練 12,288 行と評価 96 行で、旧版、
配列の重み付け、指数近似の展開、短い数値欄の変換の順に変更を加える。
この比較は表示した係数の末尾までバイト単位で照合するため、計測器と例 22 の両方に
`25d23e6b40` を使う。原点の移動とスケーリングを加えた版の数値比較には
[NumPy との照合](../../notes/verification/2026-12-20-fit-stability.md)を使う。
次の引数は旧版の例 22 と、旧版、重み付け対応版、最終版の release ディレクトリである。

```sh
python3 -B tools/script-time/fit_steps.py previous.yu old/release map/release target/release --cpu 8
```

学習と評価の時間には起動・コンパイルを含めず、出力と既知解を照合する。
Linux の `peak_kib` はプロセス起動から各実行の完了までのピーク RSS で、コンパイルを含む。
続けて最後の 2 版で小数と整数の表を別々に読み、行の組立てと検算までの時間を測る。
JSON Lines の `ns` が 1 実行の経過ナノ秒、`sample` が 0 の行は予熱である。
[結果と使用した版](../../notes/verification/2026-12-20-scale-map.md)も参照。

## 表を読み数値に変換する

[入力生成と比較](fields.py) は [例 22](../../examples/22_variable_fit.yu) の旧版と現行版から
読込み部分を取り出し、両方の VM で実行する。前節と同じ release ビルドを使う。
次の例で `old`、`new` はそれぞれの `CARGO_TARGET_DIR`。既定は LF、`--crlf` で CRLF にする。

```sh
(
    set -eu
    tmp=$(mktemp -d)
    trap 'rm -f "$tmp/previous.yu" && rmdir "$tmp"' EXIT
    git show f6a1d1558e:examples/22_variable_fit.yu > "$tmp/previous.yu"
    python3 -B tools/script-time/fields.py "$old/release" "$new/release" "$tmp/previous.yu" --cpu 8 --crlf
)
```

各スクリプトは `my magnitude` の手前までを使う。ファイルだけを走査する場合は現行版の
`my test = path test_name` より前だけを使う。[実行側](fields.rs)は各スクリプトを
一度コンパイルし、ファイル処理から出力のバッファへの書込みまでを測る。
各回で件数や合計を照合し、全標本を標準出力に JSON Lines（ns）、予熱を除く要約を
標準エラーに µs で出す。[検証記録](../../notes/verification/2026-12-20-field-ingestion.md)
に集計と変換の内訳、CLI での 1 億行の結果を示す。

## 一つの CSV から四つのモデル用標本を作る

[型付きの表の比較](dataframe.py) では、同一ビルドの VM で
`delimited` と `model_frame` の組、`delimited_frame` と `frame_sample` の組を測る。
2,048 行、説明変数 2 列、応答 4 列で、各列の欠損位置は異なる。
スクリプトのコンパイル後に、CSV の読み込み、数値変換、欠損の除外、四つの設計行列の作成、
検算用の合計と件数の出力までを測る。モデルの推定は含まない。
[実行側](fields.rs) は各回の計測後に Python の期待値と照合する。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang --lib
python3 -B tools/script-time/dataframe.py "${CARGO_TARGET_DIR:-target}/release" --cpu 8
```

Linux で利用できる CPU 番号を指定する。各方式 1 回の予熱後に順番を交替して 3 組を測る。
標準出力は JSON Lines 形式で、時間 `ns` はナノ秒、`peak_kib` はコンパイルを含むプロセス開始からの最大常駐量。
標準エラーに中央値と範囲を µs で出す。[計測条件と結果](../../notes/verification/2026-12-26-dataframe.md)も参照。

## binary64 の行列積

`--dense` では [128 行 128 列の例](dense.yu) だけを 1 組につき 4 回実行し、
残差平方和が毎回 `269074132440.0` であることを確かめる。行列の構築も含める。
両方のビルドが [§4b](../../spec/04b-arrays.md) の演算に対応している必要がある。
[検証記録](../../notes/verification/2026-12-20-binary64.md) にリビジョン、手順、結果を示す。

```sh
python3 -B tools/script-time/compare.py target/float-baseline target/release --cpu 8 --dense
```

## 文字列の行の走査

[行数と文字数の和](lines.yu) の比較には、[専用の比較器](lines.py) と新旧の
`yulang` 実行ファイルを使う。CLI の起動から終了までの時間とピーク RSS を測る。
[100 万行での検証記録](../../notes/verification/2026-12-20-line-fold.md) に手順と結果を示す。

`--file-fold` を付けると 2 本目は [分割読込み](file-fold.yu) で同じ集計を行う。
[分割読込みの検証記録](../../notes/verification/2026-12-20-file-fold.md) では
同じバイナリを両方に指定し、読込み方法による差を測った。

## グループ集計

`--groups` では両方のビルドで [分割読込みと行数の集計](group-timing.yu)、
[整数 2 列の集計](../../examples/16_grouped_file.yu) を 1 プロセスで順に実行する。
入力は 100 万行。行数、文字数、1,000 組すべての件数と合計、全体の件数と合計を照合する。
[検証記録](../../notes/verification/2026-12-20-file-groups.md) に測定範囲と結果を示す。

```sh
python3 -B tools/script-time/lines.py path/to/baseline/yulang target/release/yulang --groups --cpu 8
```

## 整数列の構築と総和

`--columns` ではグループ集計の後に [100 万要素の整数列](column-timing.yu) を一度作り、
同じ列を `fold` と `for` で順に読む。どちらも和が 499,999,500,000 になることを検査する。
時間は構築、`fold`、`for` を別々に、ピーク RSS はファイル処理を含むプロセス全体で測る。
[検証記録](../../notes/verification/2026-12-20-column-sums.md) に対象となるループと結果を示す。

```sh
python3 -B tools/script-time/lines.py path/to/baseline/yulang target/release/yulang --columns --cpu 8
```

## 2 列の絞り込みと同時集計

`--filtered` は [整数 2 列の例](filtered.yu) を両ビルドで実行する。ファイル入力は使わない。
100 万行のうち第 1 列が 499,999 より大きい行について、件数と両列の和を求める。
各起動で `fold` と `for` の結果をそれぞれ `(500000, 374999750000, 874999750000)` と照合し、
構築・各走査・全体の時間とプロセス全体のピーク RSS を報告する。

```sh
python3 -B tools/script-time/lines.py path/to/baseline/yulang target/release/yulang --filtered --cpu 8
```

## 2026-12-14 の結果

`df547446b` と `f7da8e800` を同じ条件で再計測した。
単位は 1 実行あたりの µs。括弧内は最小値と最大値、倍率は中央値の比である。

| 入力 | 変更前 | 変更後 | 高速化 |
|---|---:|---:|---:|
| [相互再帰](parity.yu) | 313.862 (309.659–314.309) | 90.651 (90.550–91.607) | 3.46 倍 |
| [恒等関数を併用する相互再帰](poly.yu) | 428.028 (426.658–428.351) | 176.114 (173.856–178.271) | 2.43 倍 |
| [単純な和](sum.yu) | 118.102 (117.896–120.439) | 30.804 (30.295–31.739) | 3.83 倍 |
| [分岐付きループ](mix.yu) | 199.640 (196.677–201.797) | 56.568 (55.242–56.719) | 3.53 倍 |

Core i7-12700、WSL2 Linux 6.18.58.1 x86-64、rustc 1.100.1、
`yu-core` の release ビルドで `syntax` を有効にした。JIT は使用しない。
[比較スクリプト](compare.py) と新旧の計測器を論理 CPU 8 に固定し、組ごとに入力順を回転させ、
組と入力に応じて新旧の順序を反転した。同時には実行しない。予熱 1 組を捨て、3 組を集計した。
ビルドを除く 3 プロセスの経過時間は 2.895 秒。JSON Lines の `sample=0` は予熱、
`ns` は各組の合計ナノ秒数である。

相互再帰は 4096 回の減算で両方とも true を返す。処理回数は入力値に比例する。
二重ループはそれぞれ 20 × 20 回で 8400、34946 を返す。処理回数は範囲の長さの二乗に比例する。
4 例とも改善幅は観測したばらつきを超えた。計測は各例につき一つのサイズに限る。
実行中の整数が符号付き 64 ビットに収まる例で、任意精度演算や handler 主体の処理、
別の処理系との同時計測には外挿できない。

[準備処理](../../crates/yu-core/src/recursive/branch/vm/word/prepare.rs) は制御列と
元の命令列を定数回走査する。リテラルの複製を含めて入力サイズに線形の追加時間と領域を使う。
元のイメージと専用の命令列を両方保持する。対象外の命令があれば通常の VM で実行を始める。
整数があふれた場合はその演算で任意精度に移り、実行済みの出力を繰り返さない。
この計測から準備時間や追加メモリの実測値は得られない。

### 文字列命令の追加後

同じ条件で `28b06af67` と `b6034383b` を比較した。経過時間は 1.485 秒。
4 例の中央値の差は 3% 以内だった。文字列を使う例は
[Wasm での計測](../../web/playground/MEASUREMENTS.md)を参照。

| 入力 | 変更前 (µs) | 変更後 (µs) |
|---|---:|---:|
| parity | 89.758 (89.672–106.555) | 90.232 (90.066–110.411) |
| poly | 179.502 (176.748–183.176) | 178.512 (178.379–179.520) |
| sum | 30.653 (30.560–30.731) | 29.839 (29.756–30.007) |
| mix | 54.638 (54.232–55.927) | 54.771 (54.710–63.317) |

## 再現

依存キャッシュのある Linux でリポジトリの直下から実行する。
CPU 8 を使用できない環境では `--cpu` を変更する。作業ツリーに未反映のソース変更があるときは、
比較する両リビジョンを別々の worktree に置く。

```sh
set -eu
d=$(mktemp -d)
git worktree add --detach "$d/base" df547446b
git worktree add --detach "$d/new" f7da8e800
for v in base new
do
    (cd "$d/$v" && cargo build --locked --offline -p yu-core --lib --release --features syntax --target-dir "$d/$v-target" -j2)
done
python3 tools/script-time/compare.py "$d/base-target/release" "$d/new-target/release" --cpu 8 > "$d/timing.jsonl"
git worktree remove "$d/base"
git worktree remove "$d/new"
echo "$d/timing.jsonl"
```

## 1,024 関数の推論と単相化

2026-12-14 に `fdc2ce19b` と `96b0c1845` の [区間推論器](../../crates/yu-core/src/recursive/branch/infer/forward.rs)を比較した。
[計測器](compile.rs) は構築済みの式に対する `Program::compile` 一回の時間を測る。
関数の SCC 分割、型推論と単相化したコードの生成を含む。
構文解析、式の構築、出力の検査・破棄、生成したプログラムの実行は計測区間外とした。
各回の検査で 1,024 個の入出力の型と引数の転送の有無を確認し、生成した入口が
5,120 個あることも確認した。

| 入力 | 変更前 (µs) | 変更後 (µs) | 中央値の比 |
|---|---:|---:|---:|
| 独立した恒等関数 | 312.197 (306.638–313.150) | 312.350 (302.872–325.105) | 1.00 倍 |
| 定数を返す相互再帰 | 6483.188 (6445.244–6653.582) | 1065.909 (1063.680–1068.498) | 6.08 倍 |
| 引数を返す相互再帰 | 25299.929 (25187.401–25400.158) | 1019.146 (1004.879–1024.654) | 24.82 倍 |

相互再帰の本体は `if true: 7 else: f_next x` または `if true: x else: f_next x`。
最後の関数は先頭を参照する。静的には一つの循環があり、入力ごとの探索が重なる。
新しい推論器は探索した辺の累計がグラフ全体の辺数を超えると、残りの入力を
64 個ずつ処理する。独立した関数では変更前後の計測範囲が重なる。
計測したグラフの大きさは一種類であり、他の大きさや形に対する倍率は求めていない。

上記の VM 比較と同じ環境・順序で 1 組 32 回、予熱 1 組の後の 3 組を集計した。
括弧内は各組の平均時間の最小値と最大値。3 プロセスの経過時間は 4.488 秒。
再現には上記の手順のリビジョンを順に `fdc2ce19b` と `96b0c1845` に替え、
計測コマンドを次のようにする。

```sh
python3 tools/script-time/compare.py --compile --cpu 8 "$d/base-target/release" "$d/new-target/release" > "$d/compile.jsonl"
```

## Lean と通常の CLI の照合

[統合定理](../../lean/Fresh/FlowProgram.lean)の対象と
[計算量に含める操作](../../lean/Fresh/Coverage.md)を参照。
[入力生成器](../../lean/RunWords.lean) は加減乗算と 3 種類の比較について
11 × 11 組の境界値を使用する。期待値は Lean の推論、単相化、命令列の変換と実行から得る。
さらに 5 通りの上端で二重ループを 2 種類ずつ実行する。全 736 行の出力を照合する。

```sh
set -eu
d=$(mktemp -d)
(
    cd lean
    lake build Fresh.FlowProgram --wfail
    lake env lean --trust=0 -DwarningAsError=true --run RunFlowBatch.lean
    lake env lean --trust=0 -DwarningAsError=true --run RunWords.lean > "$d/input.yu"
    lake env lean --trust=0 -DwarningAsError=true --run RunWords.lean --expected > "$d/expected"
)
cargo run --locked --offline -q -p yu-core --features syntax --bin yulang -- run "$d/input.yu" > "$d/actual"
diff -u "$d/expected" "$d/actual"
```

## 整数列の map と fold を三つの実行方法で照合する

64 ビットの JIT 対応環境で次のテストを使う。下の例は Linux の CPU 8 を使う。
先にビルドし、計測は一つのテストプロセスで行う。

```sh
cargo test --locked --release -p yu-core --features syntax,jit --lib --no-run
taskset -c 8 cargo test --locked --release -p yu-core --features syntax,jit --lib \
  compare_row_backends -- --ignored --nocapture --test-threads=1
```

[比較テスト](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/filtered.rs)
で 0 以上 100 万未満の各整数を `x*x+3` に写し、結果の列を合計する。
スクリプトのコンパイルは 1 回。各回の計測には列の作成、変換、集計、結果文字列の取得、
JIT を使う場合は機械語の生成と解放も含む。時間の単位は ns。
`backend=0` は二つのループの先頭命令を元に戻した VM、`1` は両方を最適化した VM、
`2` はさらに変換のループに Cranelift を使う。各回で JIT の成功回数、標準出力と
閉じた式で計算した合計を検査する。`sample=0` は予熱。続く 3 組は順序を変えて測る。
[検証記録](../../notes/verification/2026-12-20-row-expressions.md) に条件と結果を示す。

## 行番号を選んでから二列を集計する

[選択と集計の比較](../../crates/yu-core/src/effect/nominal/syntax/script/word_tests/selection.rs)
では [条件付き集計](filtered.yu) と同じ 100 万行から 50 万行を選び、件数と二列の和を求める。
Linux の CPU 8 で実行する例を示す。計測は一つのテストプロセスで完結する。

```sh
cargo test --locked --release -p yu-core --features syntax --lib --no-run
taskset -c 8 cargo test --locked --release -p yu-core --features syntax --lib \
  compare_selected_folds -- --ignored --nocapture --test-threads=1
```

`path=0` は選んだ行番号を通常の VM で順に読む。`1` は同じスクリプトで選択条件から
二列の集計へ直接渡す。`2` は比較用に、条件付きの `fold` を範囲に直接適用する。
各回の時間は入力列の構築から結果文字列取得までの ns。`sample=0` は予熱。
続く 3 組で実行順を交替する。全経路の件数と和、集計の実行回数、行番号配列の
作成回数も毎回照合する。[検証記録](../../notes/verification/2026-12-20-selected-rows.md)
に比較の範囲を記す。
