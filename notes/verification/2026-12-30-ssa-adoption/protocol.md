# 再現手順と集計方法

[比較方針](plan.md) と [設計](../../design/2026-12-30-continuation-arguments.md) も参照。

## 構成

- 比較元は `3352459dd0`。通常版は `syntax,pdf`、JIT 版は `syntax,pdf,jit`。
  比較する変更は実装コミットの `crates/yu-core` の実行系と Cargo 設定に限る。
  並行して進んだ標準ライブラリの読み込みの変更を含めない。
- `prior` は[直前の比較](../2026-12-30-ssa-plan-reuse/README.md) で使った実験版の JIT。
  `ac2ac5e54e` に `7f972431a2` の実行系の差分を適用して `syntax,pdf,ssa,jit` で構築した。
  既に変換と機械語を再利用できる。3 例では 1 回あたりの反復数が 64 のため生成条件に届かない。
  この補助比較ではコンパイル側にも版の差がある。
- Linux、Intel Core i7-12700、rustc 1.100.1、Python 3.14.4、Node 26.14.0。
  [ビルド](replay.sh) は release、Cargo.lock 固定。主比較と日常例は論理 CPU 6 に固定した。
  同じホストでほかのビルドも動いている。ディスクキャッシュは無効。
- 出力用ディレクトリは新しく作成する。リポジトリのルートで以下を実行する。
  Wasm 検査には Rust の `wasm32-unknown-unknown` ターゲットと `wasm-bindgen-cli` 0.2.130 が必要。

```bash
bash notes/verification/2026-12-30-ssa-adoption/replay.sh /tmp/yuami-adoption 6
```

## 主比較

[入力の作成](cases.sh) と [基になる 15 例](../2026-12-30-ssa-plan-reuse/inputs.sh) を使う。
[計時器](bench.rs) は同じコンパイル済みプログラムを毎回新しい VM で実行する。
プロセスの起動、読込、Prelude、ソースのコンパイル、答えの照合は実行時間に含まない。
SSA 変換、直接評価の命令準備、機械語の生成、効果を含む実行、出力の作成を含む。
旧通常版と旧 JIT 版は `run`、計数に対応する版は同じ通常経路の `evaluate_ssa` を使い、
計時外にも `run` で答えを照合した。

[集計](compare.py) は入力と構成ごとに別プロセスを使い、6 組で順序を交互に反転する。
各プロセスの初回と後半の中央値を集め、6 組の中央値と最小・最大を取る。
Yuami は 8 回予熱・8 回本測定、[Python](../2026-12-30-ssa-plan-reuse/rivals.py) と
[Node](../2026-12-30-ssa-plan-reuse/rivals.js) は 18 回予熱・18 回本測定。
他言語では同じ整数計算を局所変数と通常の関数呼び出しで実行した。
異なる言語での効果ハンドラの性能を直接比べたものではない。

[生値](paired.csv) の `ns` は実行、`compile_ns` はソースのコンパイル、
`build_ns` はその回の機械語生成の時間。すべてナノ秒。`plans` と `reused` は変換と再利用、
`steps`、`requests`、`stops`、`rollbacks` は SSA の反復・要求・打ち切り・算術失敗、
`native` は機械語の反復、`builds` と `hits` は機械語の生成と再利用の回数。
計数手段がない列には 0 を記録した。`steps` は打ち切った反復も数える。
昇格用の累計は最後まで実行した反復だけを数える。[集計表](paired.txt) の `build_ms` は
各プロセス内の機械語生成時間の合計を 6 組で比較した中央値。

## 日常例

外部の `$V2/ev` と `$EVIDENCE` の `yuami.rs`、`timer.rs`、`build.sh` が揃うときは、[16 例](../2026-12-30-ssa/controls.py) を
[CLI と同じ選択](controls.sh) で動かす。既定の入力元は
`~/.cache/yuami-bench-2026-12-30/v2` と `~/yulang-evidence-20261230`。
入力内の時計を除き、[以前の出力](../2026-12-30-ssa/daily.csv) と照合する。
`base` と `plain` が JIT なしの新旧比較、`before` と `jit` が JIT ありの新旧比較。
8 組、各 48 回予熱、24 回測定で、実時間とプロセス CPU 時間を集計した。
`geomean` は各例の変更後／変更前の時間比を幾何平均した値。
Valgrind がある場合は、[命令数の比較](../2026-12-30-ssa/instructions.sh) も通常版で実行する。
2 回目の実行部分の包括的な命令数を比較し、他のビルドの影響が大きい実時間の解釈を補う。

## 結果の照合

[差分検査](verify.sh) は Script、レジスタ VM、要求を個別に追跡する観測実行の結果とエラーを比較する。
[境界の生成](boundary.py) は最初の 2 呼び出しで 32,767、32,768、32,769 反復を完了させる。
3 回目は 0、1、63 回完了してから打ち切るか、64 回すべて実行する。4 回目は負の開始値を使う。
[照合器](boundary.rs) は呼び出しごとの初期値、答え、機械語で進んだ反復数を確認する。
[Wasm の検査](wasm.sh) は [Playground と Node](play.cjs) で Script を実行し、
[同じライブラリをリンクした検査用モジュール](wasm.rs) でレジスタ VM を別に実行する。
通常の Playground は Script を使う。

## 日常例の追試

[交互実行](interleave.py) は 4 バイナリを 1 プロセスずつ起動し、同じ論理 CPU で同じ入力を
4 回ずつ順番に実行する。順番は一巡ごとに反転した。入力ごとに各 48 回予熱した後、
各 24 回を 1 組として 8 組測定。全出力を同じ期待値と照合し、各組の中央値を
[記録](interleave.csv) した。[表](interleave.txt) の `old_ms` と `new_ms` は版ごとに
8 組の中央値を取り、`median_ratio`、`min_ratio`、`max_ratio` は各組で変更後／変更前を
計算してから中央値、最小、最大を取った。幾何平均は一括実行と同じく各版の中央値の比から求めた。
[経路の検査](coverage.rs) は両構成の変更後のバイナリと同じライブラリで、同じ 16 入力を
`RunInput` から実行し、計数付きの結果と観測実行を照合した。
