# 小数変換の計測と検証

[結果](README.md)・[計画](plan.md)・[実行側と型推論側の分担](../../design/2026-12-30-continuation-arguments.md#確定した小数への変換を実行系に渡す)。

## 再現方法

リポジトリのルートから[再現スクリプト](replay.sh)に未使用の出力先と論理 CPU を渡す。
一時ディレクトリで両版をビルドし、終了時に削除する。`PLAY=1` を付けると Wasm も照合する。

```bash
bash notes/verification/2026-12-31-checked-floats/replay.sh /tmp/yuami-checked-floats 6
```

基準は `0cffb9cfa7`、候補は同じ版に `fb711e63d2` の `crates/yu-core/src` の変更を加えたもの。
再構成したソースと計測したソースを比較し、一致を確認した。両方とも
`cargo build --release --locked -p yu-core --features syntax,pdf,jit --lib --bin yuami`
で yu-core を構成ごとにクリーンビルドし、互換な依存を再利用した。
計時用の[リンク](../2026-12-30-map-and-text/link.sh)は CLI と同じアロケータを使う。
実測では `MIMALLOC` に `libmimalloc-f291bfb0a7413c49.rlib` のパスを指定した。
該当するファイルが一つだけなら指定は不要である。

環境は WSL2 Linux x86-64、Intel Core i7-12700、rustc 1.100.1、Python 3.14.4、
Node 26.14.0。Wasm は `wasm32-unknown-unknown`、wasm-bindgen-cli 0.2.130。
計時は論理 CPU 6 に固定した。別のビルドやテストも並行していた。

## 集計

[入力と期待値](cases.py)を生成し、[計測器](measure.py)から
[既存の比較手順](../2026-12-31-recursive-code/measure.py)を呼び出す。
[実行器](../2026-12-30-map-and-text/driver.rs)は CLI と同じ `RunInput` で実行経路を選び、
型検査と命令への変換が終わったプログラムを保持する。両版ともディスクキャッシュを無効にした。
毎回新しい VM で、データの構築、計算、実行中の機械語生成、出力バッファへの書き込みを計時する。
入力ファイルの読み込み、構文解析、型検査、レジスタ命令への変換、プロセスの起動は含めない。

各入力を新旧 4 回ずつ交互に実行し、先に動かす版を入れ替える。16 回の予熱と
16 回ずつ 6 組の本測定を 1 セッションとし、プロセスを起動し直して 3 セッション実施する。
全 10,080 回の実行で数値を検算する。[記録](pairs.csv)の `base` と `jit` はともに JIT 有効である。
`group=-1` が予熱で、`first_ns` が組の先頭、`total_ns` が組の合計である。

[集計結果](pairs.txt)の予熱後の時間には、組内の中央値、6 組の中央値、3 セッションの
中央値を順に使う。`speedup` は旧版の時間を新版の時間で割ったもの、`min_speedup` と
`max_speedup` はセッションごとの倍率の範囲。初回は予熱の 1 回目、合計は予熱を含む
112 回分で、いずれも 3 セッションの中央値を使う。末尾の 3 行は 15 入力の倍率の
幾何平均をセッションごとに示す。

## 実装の検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が通った。
  ワークスペースの検査と Wasm のビルドでは組版の `Priced` と `letter` に未使用の警告が出た。
- `cargo test -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine::walk::tests`
  で再帰走査 31 件、`--test cps_runtime --test script_handler_state --test script_resumed_hygiene`
  で 685 + 18 + 30 件が通った。`--features syntax,pdf` でも再帰走査 15 件と
  `--test cps_runtime -- ssa::` の 41 件が通った。
- [継続のテスト](../../../crates/yu-core/tests/cps_runtime/ssa/float.rs)では、減算の左右、
  整数のまま保持した値の小数除算、要求への応答、途中終了、遅い段階での失敗を検査した。
  [生成コードのテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/walk/tests/compiled.rs)
  では両端 ±2⁵³ の成功、両端から外に 1 だけ離れた値での失敗、その後の再利用を確認した。
- `lean/` の `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の実行例
  24 本が通った。[CheckedFloat](../../../lean/Yulang/CheckedFloat.lean) の `interval` は
  `propext`、`Classical.choice`、`Quot.sound` に依存する。`convert`、`resume`、`pair`
  は公理に依存しない。これら 3 件は範囲内で両変換が一致するという仮定を置く。
  Rust の具体的な変換、効果の公開や機械語の正しさは証明の対象外である。

## 対照と実行経路

[日常例の生成](../2026-12-30-ssa/controls.py)には `V2/ev` のプログラムを使う。
`V2` の既定値は `~/.cache/yuami-bench-2026-12-30/v2`。このディレクトリがない環境では
日常例を省く。[期待値](../2026-12-30-ssa/daily.csv)に対して 16 本の出力を全 10,752 回照合する。
[記録](daily.csv)と[集計結果](daily.txt)は上と同じ形式である。

[経路の観測](probe.rs)は計時と別のプロセスで、各入力を `observe` で検算してから
実際の実行経路に 8 回通す。[旧版](probe-base.tsv)・[新版](probe-jit.tsv)とも
初回と 8 回目を記録する。`ssa` は公開したステップ数、`native` はそのうち機械語で
実行したステップ数。`requests` はこの経路で公開した要求数であり、`rollback` が
立っている場合にやり直した VM 内の要求は含まない。再帰走査の `compiled` は
生成コードの呼び出し回数、`resumed` はその中で再開した回数である。

## 末尾再帰の調査

`tail` は整数を受け取るたびに小数の仮引数に変換する関数を、次の呼び出しにも渡す。
この 1 本だけ旧版で 1 秒程度かかったため、計時とは別のプロセスで旧版 CLI の
ユーザー空間をサンプリングした。[1% 以上のシンボル](tail.tsv)は CPU 時間の推定比である。
`perf` 7.0.14、528 サンプル、損失 0。`/proc/schedstat` が開けないとの表示があった。
次のコマンドは [replay.sh](replay.sh) のループ内で、`mode=base` のときに実行できる。

```bash
taskset -c 8 perf record --no-buildid -e cpu-clock:u -F 499 -o "$d/tail.perf" \
  "$bin/yuami" run --depth 65536 "$d/compare/tail.yu" >"$d/tail.out"
cmp "$d/tail.out" "$d/compare/tail.out"
perf report -n --stdio -i "$d/tail.perf" --percent-limit 1 --sort symbol
```

[呼び出し処理](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/calls.rs)
は保護対象の関数引数を受け取るときに境界を記録する。`V::Crossed` で包まれた関数を
呼ぶたびに、境界ごとに実引数へ `transported` を適用し、戻り先を積んで内側へ進む。
サンプルのうち `Machine::call` が 36.55%、`V::transported` が 26.70%、`Machine::push` が
12.88% だった。経路の内訳を補う観測で、これだけから境界の個数や計算量は決められない。

[集計補助](summary.py)で全入力、`tail` を除く入力、日常例を[別々に集計](summary.txt)した。
`short` は `partial` と同じ形であり、同一プロセス内で先に実行した入力の機械語を使う
場合がある。各入力の初回は、プロセス起動直後の性能を保証しない。

## 出力と計測枠

[15 本の答え](outputs.tsv)について、[比較器](../2026-12-30-indexed-sums/check.rs)で
Script、通常のレジスタ実行、観測付き実行を照合した。両版とも CLI の出力を
独立に算出した期待値と照合した。短い 1 本を除く 14 本は
[12 段階の深さ制限](../2026-12-30-everyday-integration/depth.rs)でも通常のレジスタ実行と
観測付き実行を比較し、新旧 168 件の成否と出力またはエラーが一致した。
[継続の回帰検査](../2026-12-18-resumptions/run.py)でも新版の 592 組がすべて一致した。

[Playground](../2026-12-30-map-and-text/play.cjs)では Node から Wasm の `run` と `rerun` を
実行した。15 本とも両方の出力が期待値と一致し、その期待値が基準版の結果とも一致した。
Playground は Script を実行する。ブラウザの UI、通常版の速度、型推論と組版の所要時間、
ワークスペースの全テストは今回の検証範囲に含めていない。

計時用の両実行器は、それぞれのビルド直後にリンクした。検算用に旧版のライブラリを
後からリンクしようとしたとき、共有ビルド先の依存が入れ替わっていたため、同じ旧版の
ライブラリを別のビルド先で作り直した。旧版の CLI と計時用実行器はそのまま使った。
再現スクリプトでは次の版のビルド前に検算と経路の記録を終える。

最初の比較では 340 秒の制限で 3 セッション目の `tail` が中断した。先頭 2 セッションの
全結果を残し、[中断したセッションの完了分](interrupted.csv)は集計に使わなかった。
`measure` のループを `range(2, 3)` として 3 セッション目だけを同じ入力順と新旧の順序で
先頭から取り直した。再現スクリプトは 3 セッションを連続して実行する。

[実行時間の記録](meter.tsv)の列は外側のコマンド名、経過秒数、終了コードである。
中断した実行を含めて計測対象は 17 プロセス、計測器を含む経過時間の合計は 508.65 秒。
内訳は 3 セッションの新旧 6、取り直しの 2、日常例の 6、経路の観測 2、
旧版 CLI のサンプリング 1。ビルドと計時を伴わない検算は含めていない。

## 統合後の確認

計測後に組版の変更が入った `bc15abf306` 上に変更を載せ直した。
実行系の差分と Lean のソースは載せ直しの前後で一致した。統合後に JIT 版の
再帰走査 31 件と実行・効果関連 733 件、整形、依存グラフ、ワークスペースの検査を
再実行し、すべて通った。計時、通常版、Wasm と Lean の検査結果は統合前のものである。
