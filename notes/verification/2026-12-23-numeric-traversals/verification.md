# 走査と特異値の検査と再現手順

[結果](README.md)と[計測器](../../../tools/script-time/README.md)を参照。

## 測定した版

初期版は `3567b76ac6`、直前の版は `22b87fe686`。初期版は読み込み後の
6 入力の比較に用いた。通常版と JIT 版の Git ツリーは
`d4c26e8808e109d35dbe45612dbf12e3ef8943ad`。
先に本筋に入った `663d36cecc` と手元の 21 件目は同じツリーだった。
このコミットに直接残り 9 件を適用したツリーは、測定した版と一致した。

公開前に別の変更が本筋に入ったため、測定したソースを取り出すには、
公開された履歴から以下のように残り 9 件の差分を適用する。
`$work` にはリポジトリの外にある空の作業ディレクトリの絶対パスを指定する。
以下の手順で取り出した差分の
22 ファイルは測定したソースとバイト単位で一致した。

```bash
set -eu -o pipefail
record="$PWD/notes/verification/2026-12-23-numeric-traversals"
src="$work/measured"
mkdir "$src"
git archive 663d36cecc | tar xf - -C "$src"
git diff --binary 99fdb5c5de 7eabcd15ed | (cd "$src" && git apply)
cd "$src"
```

本筋の `99fdb5c5de` に残りを載せた `7eabcd15ed` でも、下記の整形、依存関係、
ワークスペース、Wasm の検査を実行した。通常版で `cli_cps`、`cps_runtime`、
`script_stats` の `bioc_singular`、JIT と `cps-experiment` を有効にした版で
`cli_cps`、`cps_runtime` と下記のライブラリ内テストを再実行した。814 件が合格し、
既定で無効の性能測定 2 件は実行していない。Lean のファイルは測定した版と一致した。

## ビルド

Linux x86-64、WSL2 6.18.58.1、Intel Core i7-12700、rustc 1.100.1。
通常版の feature は `syntax,pdf`。JIT 版は同じソースに `jit` を追加し、
Cranelift 0.135.11 を使った。値の照合と時間の比較に同じ release バイナリを使った。

以下では `$base_tree` を直前、`$early_tree` を初期版の別 worktree とし、
`$work` は上で用意したディレクトリとする。測定用ソースのルートから実行する。
各ビルドの後に release ディレクトリを丸ごと保存する。各ディレクトリの
`mimalloc` の rlib は一つ。実際の比較用 worktree は各ビルドの後に外した。
初期版から作業中のソースに戻るときに古い `yu-syntax` の再利用でビルドが失敗したため、
作業専用の出力先でローカル 4 クレートの release 成果物を取り除いた。
各版の構文ライブラリがそれぞれのソースからコンパイルされたことをログで確かめた。

```bash
export CARGO_TARGET_DIR="$work/target" CARGO_BUILD_JOBS=4
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
ulimit -s 65536
old="$work/baseline"
early="$work/original"
new="$work/default"
native="$work/target/release"
(cd "$base_tree" && cargo build --release --locked -p yu-core --features syntax,pdf --lib --bin yulang)
cp -a --reflink=auto "$native" "$old"
(cd "$early_tree" && cargo build --release --locked -p yu-core --features syntax,pdf --lib --bin yulang)
cp -a --reflink=auto "$native" "$early"
cargo clean --release -p yu-core -p yu-syntax -p chasa-recover -p yumark-editor
cargo build --release --locked -p yu-core --features syntax,pdf --lib --bin yulang
cp -a --reflink=auto "$native" "$new"
cargo build --release --locked -p yu-core --features syntax,pdf,jit --lib --bin yulang
```

## 出力と診断

[照合スクリプト](equivalence.py)は、同じパスのソースに対して終了コード、
標準出力、標準エラーを照合する。通常の照合では検査済みイメージの保存と読み込みを止める。
統計の二つの例の入力は R の `datasets::iris` と `datasets::airquality` から CSV にする。

別に同じキャッシュ領域で直前の版、通常版、JIT 版、直前の版の順に
一つのファイルを各 2 回実行する。保存後に同じパスへ引数を読むコードを書き加え、
変更前のイメージで実行されず、毎回異なる引数が出力に届くことも検査する。
ホスト操作を含む実行イメージは保存対象外である。

```bash
python3 -B "$record/equivalence.py" "$old/yulang" "$new/yulang" "$native/yulang" --examples
```

統計の単独プログラム 58 本、Bioc 11 本、Bioc のファイル入力 4 本、
ガイドの 131 例、メソッドの 67 組、公開名の一括検査 1 件の計 272 件を照合した。
このほかに桁あふれ、非有限値、捕捉値、二重の走査、最初の失敗、継続の複数回再開、
呼び出し深さなど 15 件を照合した。全 287 件で 3 版の終了コードと両方の出力が
バイト単位で一致した。キャッシュを共有する検査も通った。

初回は共有環境でメモリの逼迫が起こり、直前の版で `examples/stats/comparisons.yu` が
60 秒の上限に達した。単独実行の完了を確かめ、各実行の上限を 300 秒にして
最初から照合し直した。時間の比較とは独立した検査である。

## 実装と核の検査

実行したテストの合格数は次の通り。同じテストを機能構成を変えて実行した場合も各回を数えた。

| 構成 | 範囲 | 合格 | 既定で無効 |
| --- | --- | ---: | ---: |
| 通常 | `script_stats` の `bioc_singular` | 8 | 0 |
| 通常 | `cps_runtime` など結合テスト 12 群 | 1,458 | 0 |
| 通常 | ライブラリ内の対象テスト | 256 | 13 |
| 通常 | `cli_cps` | 57 | 0 |
| JIT と `cps-experiment` | `cli_cps` と `cps_runtime` | 372 | 0 |
| JIT と `cps-experiment` | ライブラリ内の対象テスト | 69 | 2 |

2,220 件が合格した。既定で無効の 15 件は独立した性能測定や外部フォントを要する検査。
全ワークスペースを対象にしたのはビルド検査である。変更途中には
`f23d0506e0` を土台にした版で、`script_stats` の Bioc 120 件と
`script_file_chunks` の Bioc 21 件にも合格した。これらは上の表に含めない。

```bash
export RUST_MIN_STACK=33554432
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
export CARGO_PROFILE_DEV_CODEGEN_UNITS=128 CARGO_PROFILE_TEST_CODEGEN_UNITS=128
base=(cargo test --locked -p yu-core --features syntax,pdf)
jit=(cargo test --locked -p yu-core --features syntax,pdf,jit,cps-experiment)
export YULANG_CACHE=off
"${base[@]}" --test script_stats -- bioc_singular:: --test-threads=2
"${base[@]}" --test script_rows --test script_nested_columns --test script_modules \
  --test script_reexports --test script_reference_annotations --test script_text \
  --test cps_runtime --test script_escape --test script_handlers --test script_resumed_hygiene \
  --test junction --test fold -- --test-threads=2
"${base[@]}" --lib -- 'script::' '::vm::sum::' 'branch::dense::' 'vm::lists::dense::' --test-threads=2
unset YULANG_CACHE
"${base[@]}" --test cli_cps -- --test-threads=2
"${jit[@]}" --test cli_cps --test cps_runtime -- --test-threads=2
YULANG_CACHE=off "${jit[@]}" --lib -- '::word_tests::' '::vm::sum::' '::lanes::' '::dense::' --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check -p yu-playground --locked --target wasm32-unknown-unknown
```

[設計上の条件](../../design/2026-12-22-cps-runtime.md#数値区間を複数要素に適用する条件2026-12-23)
を [RegisterCalls](../../../lean/Yulang/RegisterCalls.lean) と
[BlockQR](../../../lean/Yulang/BlockQR.lean) で扱った。
`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
[Lean CI](../../../.github/workflows/lean.yml) の `--run` 24 件を実行した。
追加した 12 項目の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
`ordered_scans` と `deferred_normalization` は公理に依存しない。
走査と QR の補題には、個々の更新について通常の評価と一致することや、
行ごと、ピボットごとの順序が保たれることなど、それぞれ異なる前提がある。
Rust の命令の認識、浮動小数点の実装、機械語、メモリアクセスは証明の範囲外である。

## 計測

CPython 3.14.4、NumPy 2.3.5、R 4.5.2。R と NumPy は同じ OpenBLAS 0.3.32、
スレッド数は 1。R は `r-base-core` 4.5.2-1ubuntu2、BLAS は
`libopenblas0-pthread` 0.3.32+ds-5 を使用した。
ローカルに展開した R の実行ファイルに `--no-echo --no-restore` を渡し、
`Rscript --vanilla` 相当の起動をシェルで行った。新規プロセスの計測にはこの起動も含む。
各計測器は論理 CPU 8 に固定した。ほかの作業とマシンを共有したため、
比較は同一実験内に限る。入力数を変えた漸近性能の実験は行っていない。

```bash
t=tools/script-time
args=("$old" "$new" --jit "$native" --cpu 8)
python3 -B "$t/languages.py" "${args[@]}" --reference "$early" --pairs 5
python3 -B "$t/languages.py" "${args[@]}" --case wide --case dense --block-size 4096 --pairs 5
for input in higher average dense
do
  python3 -B "$t/launch.py" "${args[@]}" --case "$input"
done
in="$work/inputs"
python3 -B notes/verification/2026-12-23-bioc-callbacks/inputs.py "$in"
for pairs in 3 5
do
  python3 -B "$t/pipeline.py" "$old" "$new" examples/bioc/views.yu "$in/views.out" --cpu 8 --pairs "$pairs"
  python3 -B "$t/pipeline.py" "$old" "$new" "$in/mean.yu" "$in/mean.out" --cpu 8 --pairs "$pairs"
done
```

- `languages.py` は各入力を 1 回予熱し、順序を入れ替えて 5 組を測る。
  Yulang はソースを一度コンパイルし、各標本では新しい VM を使う。
  JIT は各標本でコードを生成、実行、解放する。出力の作成と検査も時間に含む。
  R と Python は同じセッションで入力を作り直して値を返すまでを測り、直後に値を検査する。
  Yulang の出力は全バイト照合した。他言語の特異値は直交列では解析値と相対誤差
  3×10⁻¹¹ 以内、非直交列では Yulang の期待値と相対誤差 10⁻¹⁰ 以内で照合した。
- `launch.py` は 1 回予熱後に 3 組を測る。起動、読み込み、実行、出力、終了を含む。
  保存時には版ごとに新しいキャッシュディレクトリを使い、予熱後の検査済みイメージの
  inode、サイズ、更新時刻が変わらないことを検査する。利用回数は直接測っていない。
- [CSV](samples.csv) の `warmed` は読み込み後、`large` は 4,096 行、
  `proc` は新規プロセス、`pipeline` と `repeat` は小さい入力の 3 組と追加の 5 組。
  `reference` は初期版、`baseline` は直前、`candidate` は通常版、`jit` は JIT 版。
  予熱列を除いた各標本から最小・中央値・最大を求めた。

## 計測の規模と採否

通常版と JIT、過去の版、他言語、起動と変換の費用を切り分けるため、
利用者の承認を得て計測枠を広げた。
上の表に使った 9 回は計測側と実行側合わせて 149 プロセス、実時間の合計は
263.214 秒。試作の選別と診断を含む全 52 回は 384 プロセス、470.358 秒。
実時間には各計測器によるワーカーのコンパイルを含む。プロセス数には
コンパイラ、外側の記録用シェル、時間を採らない照合とテストを含めていない。

- 数値の区間全体を調べる処理、独立な演算の列、順序を保つ走査、
  QR の回転を段階的に測った。QR 単体では、空でない更新で NaN の表現を
  最後に一度そろえる方式も比較した。全ビットが一致し、負荷が下がった回の
  実時間の中央値も短くなったため採用した。
- 外側のループを一行専用の機械語に分ける試作は入力による差が大きく、
  生成するコードの種類が増えるため採用しなかった。
  Cranelift の最適化を弱めた試作にも一貫した短縮は見られなかった。
  レジスタ割り当てを一回の走査で済ませる試作は直前の値を使う反復が遅くなった。
