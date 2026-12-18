# 通常のスクリプトの最初の出力と実行後の型検査（2026-12-18）

対象は `0e70c870d8`。前回の[一括コンパイルの比較](2026-12-18-compile-scripts.md)に続き、
[先行実行](../design/2026-12-18-run-before-check.md)で最初の出力が早くなるか、
残りの検査まで含めると遅くなるかを区別した。前回の 16 起動に加え、
最大 60 秒の 1 起動についてユーザーの承認を得た。

## 処理の範囲

[実行入口と分割](../../crates/yu-core/src/effect/nominal/syntax/script/demand.rs)は
`yulang run` と `Prelude::run_at` で使う。値の初期化や公開関数、実行する式を先に扱う。
独立した非公開関数の候補名について、引数名やラベルとの一致も接続として扱う。
同名の関数、取込み、独自の型、原稿など、分割できない入力は全体を先に検査する。
単独で解決できるか分からない名前の読出しは実行側に寄せる。
`check`、`test`、`compile_at` と原稿セッションでは分けない。

分割には文ごとの候補の索引、必要な印と作業列、まだどちら側か決まらない文の間の
参照を使う。構文木の大きさを N、文数を V、候補名の出現数を E とすると、名前の
ハッシュ表の平均定数時間を仮定して走査は O(N)、必要な文の伝播は O(V + E)。
各文が作業列に入るのは高々 1 回。候補をすべて必要と判断した場合は、残りの候補の
調査を省ける。分けるときも解析済みの構文木を共有し、宣言や式の位置を変えない。
両側でコンパイラの初期化と終端の検査が必要になる。後半の検査にも通常のコンパイラを
使うため、検証のための命令生成まで省けるとは限らない。VM を呼ぶのは前半の 1 回だけ。

## 測定

Linux x86-64、Core i7-12700、rustc 1.100.1。比較には同じ release ビルドを使った。
`CARGO_TARGET_DIR` は専用のビルド先、`probe` は出力先の絶対パスとする。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang
PYTHONPATH=tools/census/inference_time python3 -B -c \
  'from compile_probe import compile_probe, Path, sys; compile_probe(Path(sys.argv[1]), "run_before_check.rs", sys.argv[2], ["yu_core"])' \
  "$CARGO_TARGET_DIR" "$probe"
timeout 60 taskset -c 4 "$probe"
```

[計測器](../../tools/census/inference_time/run_before_check.rs)は 22,255 バイトの
単一ファイルに非公開関数 512 個を置き、128 個を使う。標準 prelude と入力は計測前に
用意する。同じプロセスで全体を検査してから実行する `compile_at` と `run` の組と、
`run_at` を交互に比べた。最初の空でない書込みを受けた時刻と、検査を含めて関数が
戻った時刻を各回の開始から測る。端末の描画や CLI 起動は含めない。
標準出力が `42` と改行だけで、結果 128 個のうち先頭が `()`、他がすべて `42` であることを照合した。

予熱 1 組、本計測 3 組。1 起動で約 0.122 秒、前回からの累計は 17 起動、約 16.72 秒。
単位は ms、括弧内は最小値〜最大値。

| 区間 | 全体を先に検査 | 先行実行 |
| --- | ---: | ---: |
| 最初の書込みまで | 13.675 (12.999〜13.838) | 7.890 (7.490〜7.977) |
| 型検査を含む完了まで | 13.780 (13.096〜13.938) | 13.487 (12.942〜13.640) |

最初の出力までの時間は 3 組すべてで短く、中央値は 42.3% 減った。
完了時間は範囲が重なり、差の向きも一定でなかった。今回の採用理由は出力の早さである。
未使用の関数が多い合成入力 1 種の結果であり、一般のファイルでの短縮率、
分割できないときの追加費用、ピークメモリは未測定である。

## 検証

- `cargo test --locked -p yu-core --features syntax,pdf --test script_order --test script_shape_diagnostics`
  で 31 件通過。[実行順のテスト](../../crates/yu-core/tests/script_order.rs)で
  実行に使う関数の誤り、未定義名、未使用の関数の型エラー、初期化と捕捉、
  前方参照、出力の回数、診断の範囲を確認した。実行時の中断、ホストの機能不足、
  書込み失敗と型エラーが重なる場合も区別した。
- `timeout 360 cargo test --locked -j4 -p yu-core --features syntax,pdf --lib --tests -- --test-threads=3`
  で 1,983 件通過。既定で無効な手動計測は 12 件。
- `cargo fmt --check`、`rustfmt --edition 2024 --check tools/census/inference_time/run_before_check.rs`、
  `cargo xtask check-graph`、`cargo check --locked --workspace` が成功した。
- 時間を測らず、前回と同じ通常の例 40 本を `compile_at` と `run` の組、
  および `run_at` で実行した。各例の標準出力と結果の列が一致した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  [Lean CI](../../.github/workflows/lean.yml)の実行例 24 件が通った。
  公理の許可リストは Yulang 141,832 宣言、SpecExamples 41 宣言を検査した。
  [核の 3 定理](../../lean/Yulang/RunBeforeCheck.lean)に公理依存はなかった。
  Rust の分割と全体の型検査の同値は証明の対象外である。
