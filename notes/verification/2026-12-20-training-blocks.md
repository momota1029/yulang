# 回帰の反復で変換済みの訓練行を使う

[例 22](../../examples/22_variable_fit.yu) の同じ訓練・評価を、初回に数値行を保存する場合と
各回で CSV を読み直す場合で比較した。説明変数 16 列、訓練 12,288 行、評価 96 行で、
起動から学習・評価・出力までの中央値は 4.95 秒から 3.54 秒に短縮した。
1 億行でのモデル学習や、列数と行数を変えたときの速度は未測定。

## 処理と保存量

初回の走査で各行のラベルと入力形式を検査し、線形回帰とロジスティック回帰の最初の更新を共有する。
各訓練行について、ラベルを 0.0 または 1.0 に変換し、切片、説明変数とともに
[数値行の表](../../lib/std/io/float_rows.yu)へ 1 回追加する。連続値の応答は再利用しない。
2 回目以降は各回の係数を固定し、行番号順に数値行を取得して重みを計算し直す。
`--reread` では各回ともファイルを開き直して同じ重み付き QR 更新を行う。
評価ファイルはどちらも学習後に 1 回だけ読む。

[ネイティブの表](../../crates/yu-core/src/effect/nominal/syntax/script/host/float_rows.rs)は
1 行を w バイトとして k = max(1, ⌊65536 / w⌋) 行ずつ区切る。
k 行そろうごとにヘッダーなしで一時ファイルへ追記する。
最後の未完成ブロックはメモリに残す。読込み時は直前の 1 ブロックを保持する。
行 i は ⌊i / k⌋ 番目のブロック内の (i mod k) × w バイト目から始まる。
全行の位置やブロック一覧は保持しない。幅が 64 KiB を超える場合は 1 行が 1 ブロックになる。
同じ実行のホストで binary64 のビット列をそのまま読み書きする。
保存用ファイルは `tempfile::tempfile()` で開き、表の破棄時に閉じる。
実行ごとに表の集合を作り、未処理の異常終了で実行を抜けるときも解放する。

- n 行の一時ファイルの長さは ⌊n / k⌋ × k × w バイト。
  説明変数が d 列の例 22 では w = 8(d+2)。16 列なら w = 144、k = 455。
  今回は 27 ブロックで 1,769,040 バイト、末尾は 3 行。1 億行なら
  14,399,985,600 バイト（約 13.4 GiB）になる計算である。
- 1 表の保持領域は O(65536 + w)。行を取り出すたびに返り値の列を作る。
  例 22 ではこのほかに O((d+1)²) の QR 状態、読込み領域、最長行などを使う。
  アプリケーション側で返り値を全行保存した場合の領域、OS のファイルキャッシュ、
  一時領域がメモリ上にあるときの使用量は、表の保持領域とは別に見積もる。
  一時ファイルの作成・読書きに失敗すれば異常終了する。元データを一時保存しない運用では
  `--reread` を選び、実行中はファイルを変更しない。

## 比較条件と結果

`60b4cc8a62`、Core i7-12700、WSL2 Linux 6.18.58.1、rustc 1.100.1、release。
[入力生成と照合](../../tools/script-time/compare.py)の 16 列の符号付き単位ベクトルの表を使い、
ラベル以外は小数 6 桁、改行は CRLF とした。1,536 行を 8 回繰り返した訓練ファイルは
1,933,440 バイト、評価ファイルは 15,105 バイト。
[再現スクリプト](../../tools/script-time/training-blocks.sh)で次のように実行できる。

```sh
cargo build --locked --release -p yu-core --features syntax --lib --bin yulang
bash tools/script-time/training-blocks.sh 8
```

論理 CPU 8、予熱 1 組の後に 3 組。組ごとに先行側を交替し、GNU time で CLI の
経過時間とピーク RSS を記録した。CLI 8 起動、予熱を含む合計 33.41 秒。
入力生成、ビルド、結果の比較は区間外。Lean の公理監査が並行した。

| 訓練行の供給方法 | 経過秒の中央値（最小〜最大） | ピーク RSS の中央値（最小〜最大、KiB） |
| --- | ---: | ---: |
| 各回で CSV を読む | 4.95（4.82〜4.96） | 20,076（20,004〜20,216） |
| 初回に保存して再利用 | 3.54（3.47〜3.58） | 20,216（20,076〜20,216） |

全体で約 1.40 倍。RSS の観測範囲は重なる。どちらも更新は 5 回で、再利用により
訓練 CSV の走査は 5 回から 1 回になった。学習の反復で読み出すブロックは合計 108 個。
物理ストレージの転送量、割当回数、各処理単独の時間は測っていない。
全 8 回で出力はバイト単位で一致し、係数と損失の既知解との絶対誤差は 10⁻⁹ 未満、
混同行列は (32, 16, 16, 32)。同梱データと 1,536 行の小数の表でも、変更前の
`e52a6e9a44` の CLI と例 22 の組と、変更後の既定実行の全出力が一致した。

## 検査範囲

- [TrainingBlocks](../../lean/Yulang/TrainingBlocks.lean) の `rows_push`、`saved_rows`、
  `read_eq`、`address` は `propext`、`tail_bound` は公理依存なし、`pass_eq` は
  `propext` と `Quot.sound`、`in_tail` はそれらと `Classical.choice` に依存する。
  純粋な行更新の順序と自然数上のアドレス計算を扱う。Rust、ファイル I/O、丸め誤差、
  推定の収束までは証明していない。`lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  [Lean CI](../../.github/workflows/lean.yml)の実行例 24 本が成功した。
- [Yulang からの検査](../../crates/yu-core/tests/script_float_rows.rs)は型、モック、
  2 回の継続再開、閉じた ID の無効化、境界違反、別ファイルからの利用、退避と再読込みの
  一致、一時領域が使えない場合、異常終了時の片付けを扱う。ホスト単体では読込み後の追加、
  ビット列、1 行がブロックを超える場合、短い読込みを検査した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo check --locked --target wasm32-unknown-unknown -p yu-playground` が成功。
  `cargo test --locked -p yu-core --features syntax` で debug の
  `--lib -- host::float_rows:: script::document:: vm::handlers:: vm::lists::` は 66 件成功。
  `script_file_chunks` と `script_float_rows` は debug でも計 21 件成功。
- release は上の 2 対象と `script_file_at`、`script_file`、`script_arrays`、`script_lists`、
  `script_handler_state`、`script_handlers`、`script_choice`、`script_order`、`script_net`、
  `cli_input` の計 181 件成功。`cli_input` の既存の 1 件は旧版でも描画処理の除去に失敗し、
  意図した異常系を実行できなかった。例の現行の import 名に合わせて入力の置換箇所を直し、
  期待値を保って同対象の 12 件を再検査した。Rust の全テストは未実施。
