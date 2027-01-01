# 再現方法と測定条件

Linux x86-64、Git、Rust、GNU timeout、taskset、Python 3 と Node.js を使う。
リポジトリのルートで、未作成の出力先と別々の物理コアの CPU 番号を指定する。
Playground の検査は wasm32-unknown-unknown ターゲットと wasm-bindgen CLI を使う。

```bash
here=notes/verification/2027-01-01-wide-resume
bash "$here/replay.sh" /tmp/yuami-wide-resume 2 0
bash "$here/play.sh"
bash "$here/weights.sh"
(cd lean && lean --trust=0 -DwarningAsError=true "../$here/Wide.lean")
```

[再現スクリプト](replay.sh)は基準コミットのコードと、その cps 以下に実装差分を
適用したコードを別々に release ビルドする。どちらも通常版は syntax,pdf、
JIT 有効版は syntax,pdf,jit を使う。計測時はビルド済みの依存ライブラリを再利用した。
計時と検算は別に行う。第 4 引数に initial を指定すると、短い周回を変更する前の
[初回の比較](initial/results.tsv)も再現できる。初回の計時では grow31、resume32、
resume91、resume92、resume93 を除いた。初回の照合の記録は 277 本で、再現
スクリプトではこの段階でも 5 例の全桁と符号判定を追加した 287 本を照合する。
第 4 引数に short を指定すると[短い周回を追加した段階](short/results.tsv)になる。
省略時は二項係数と周期判定の変更も含む。主なテストのコマンドを次に示す。

```bash
cargo test --locked -j4 -p yu-core --features syntax,pdf --lib -- \
  machine::direct::branch::traverse machine::direct::integer program::series:: \
  machine::evidence::shallow machine::evidence::forward --test-threads=2
cargo test --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- \
  cps::program:: script::cache:: --test-threads=3
cargo test --locked -j4 -p yu-core --features syntax,pdf,jit --no-fail-fast \
  --test cps_runtime --test cli_cps --test script_handler_state \
  --test script_resumed_hygiene --test script_bind -- --test-threads=3
cargo test --locked -j4 -p yulang-dap --test execution -- --test-threads=3
cargo fmt --check
cargo xtask check-graph
cargo check --locked -j4 --workspace
cargo check --locked -j4 -p yu-playground --target wasm32-unknown-unknown
```

## 照合

[検査](check.sh)は[前回](../2027-01-01-minimal-polynomials/protocol.md)の
251 本に今回の 18 本の全桁版と符号判定版を加えた。入力、出力の組は
[inputs.py](inputs.py)が独立に算出する。相互再帰の結果を比較式に直接入れると
基準版で pong の a+b に Unsupported(MlArgument) が出るため、符号判定版は
新旧ともに one 0 の返り値に名前を付けてから比較する。

[集計](check.tsv)は各深さに対する出力またはエラー、要求・再開・転送の回数、
ハンドラの選択列を含む照合結果である。[観測実行の内訳](observed.tsv)は
通常実行の高速化を無効にした経路の記録であり、通常実行の周回の採用は
[専用テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/evidence/shallow/tests/wide.rs)
で計数する。テスト時のカウンタは継続の引き渡しが確定した後でのみ加算する。
別に [144 本](orders.py) で引数の位置を変え、自己再帰と相互再帰の両方で
短い周回から行列計算に切り替わる前後を照合する。3 本の深さ上限を 0〜1,036 で一つずつ変え、
[初めて成功する深さ](depth.tsv)も照合する。

通常版・JIT 有効版の CLI で今回の 18 本は[全桁](digits.sha256)を検査する。
継続を運ぶ 100 万段は変更後だけで [独立な計算](../2027-01-01-matrix-powers/other/fib.py)
と比較する。[Wasm](play.sh) でも大きな二つの入力はレジスタ実行で別に比べる。

## 時間

[計画](plan.md)と[計時スクリプト](timing.sh)を参照。
[前回までのドライバ](../2027-01-01-matrix-powers/measure.py)に今回の符号判定版を
追加した。毎回 VM を作り、結果をメモリに出力する。コンパイルと起動は計時外。
キャッシュを切り、同一 CPU で新旧を交互に実行する。CPU を替えるときは先後を
逆にする。各入力を各版で 4 回予熱してから 9 回計測し、3 セッション繰り返す。
継続を運ぶ 100 万段は変更後の第 1 セッションだけを測る。

各 CSV の時間は ns。予熱の最初の時間と、本測定の実時間の中央値・最小・最大、
CPU 時間の中央値を記録する。[集計](results.tsv)の時間は μs。3 セッションの
中央値の中央値を採用した。速度比は旧版を新版で割った値で、low と high は
セッションごとの比の両端。日常例 16 本の比は幾何平均である。

Python と Node は前回と同じ[逐次計算と倍加法](../2027-01-01-matrix-powers/other/fib.py)
をそれぞれ 3 回予熱後に 9 回測る。両者は計算関数のみを測り、効果や再開を
実装していない。全桁の一致は計時外で毎回検査する。

## 交互に実行する場合と連続で実行する場合

[実行順だけを変える検査](sequence.py)は JIT 有効版の新旧 2 プロセスを
同じ CPU 2 に置き、4 入力について繰り返す。各入力で 3 組測る。交互の場合は
予熱 4 回と本測定 9 回の各回で先後を入れ替えるため、直前も同じ版のときと、
別の版のときが交互に現れる。連続の場合は一方を予熱から本測定まで続けて
実行してから他方を測る。組を替えるごとに測定法と新旧の先後も入れ替える。
[生値](sequence.tsv)の列 −4〜−1 が予熱、0〜8 が本測定で、単位は ns。
交互の場合、新版の直前が旧版なのは session と列番号の和が偶数のときである。
JIT 有効版はビルドの構成を表す。計測した入力はレジスタ実行を確認したが、
ネイティブコードが生成されたことを意味しない。

## 環境と計時の総量

Linux x86-64、Core i7-12700 の異なる物理コア 2 個、rustc 1.100.1、
Python 3.14.4、Node v26.14.0。各版とも同一ホストを他のビルドと共用した。
最終比較の直前・直後の 1 分負荷平均は 13.51、14.00。実行順の追試はその直後。
主比較は初回 26.486 秒、短い周回を追加した版 8.673 秒、最終版 18.954 秒。
順序の切り分けが 0.457、0.999 秒、[添字の実験](signed.md)が 0.828、0.801 秒。
依頼者の許可を受けた拡大枠で、計時ドライバと子は 104 プロセス、計 57.198 秒。
ビルド、CPU の空き待ち、照合、証明検査は別に行った。
