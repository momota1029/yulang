# 計測と検算の手順

[計画](plan.md)・[結果](README.md)。Linux x86-64、Intel Core i7-12700、rustc 1.100.1、
Python 3.14.4、Node 26.14.0、OCaml 4.14.2、Valgrind 3.26.0。
Cargo.lock 固定の release ビルドで、通常版は `syntax,pdf`、JIT 版は `syntax,pdf,jit`。
今回の走査は両方で同じ実行器を使う。計時は論理 CPU 6、Callgrind は CPU 4 に固定した。
ほかのビルドと検査が並行した。

`603980c640` を基準とし、同じソースに実行器の変更だけを加えたものと比較した。
一次計測の版は `eda7f37848`。計時用ソースの固定後に Rust の整形と解放のテストを加えた。
終端の判定を追加した版は `cc656d27d7`。最終計測の Rust ソースと一致する。
ビルドでは依存を再利用し、構成ごとに yu-core をクリーンビルドした。
[一括手順](replay.sh) ではビルド先を分ける。リポジトリのルートで、新しい出力先を指定する。

```bash
bash notes/verification/2026-12-31-tree-folds/replay.sh /tmp/yuami-tree-folds 6 4
```

Wasm は `wasm32-unknown-unknown`、wasm-bindgen-cli 0.2.130 と Node を使う。
[計測用のリンク](../2026-12-30-map-and-text/link.sh) は CLI と同じアロケータを使う。
複数の mimalloc が残るビルド先では `MIMALLOC` に `libmimalloc-f291bfb0a7413c49.rlib` の
パスを指定した。日常例は `V2/ev` がある場合に実行する。`V2` の既定値は
`~/.cache/yuami-bench-2026-12-30/v2`。

## 計測の単位

- [実行器](../2026-12-30-map-and-text/driver.rs) は CLI と同じ `RunInput` を用意する。
  起動・入力の読み込み・コンパイルを除き、毎回新しい VM と出力バッファで最後の出力までを測る。
  走査用の変換は計時に含む。[計測](../2026-12-30-map-and-text/paired.py) は
  4 構成でそれぞれ 1 プロセスを保ち、4 回ずつ順序を反転して 16 回で 1 組とする。
  予熱 1 組と本測定 6 組で 1 セッション、全 3 セッション。組、セッション、全体の順に
  中央値を取る。時間比の範囲は対応するセッションごとの比から求める。
  `base` と `plain` が通常版の旧・新、`before` と `jit` が JIT 版の旧・新。
- [13 本](prepare.py) のうち [木と鎖](trees.py) は構築と複数回の走査を含む。
  `inorder` と `reverse` は毎回初期値を変え、順番に依存する値を求める。
  `captured` は関数が捕捉する閾値を、`stateful` は初期値を変え、別の変数に走査順を記録する。
  `chain` は末尾再帰。`leaves` は葉に渡した関数の結果を足し、`expr` は変数の値を
  変えて同じ式を評価する。辞書の `create`、`probe`、`replace`、`remove` と
  `wordcount` は[前回の入力](../2026-12-30-map-and-text/prepare.py)を使う。
  `many` は頻度表の `mixed-4096` と同じ文字列を使う。
  [短い 13 本](short.sh) は同じ方法で別に測る。
- [Python](controls.py) と [Node](controls.cjs) は同じ木を同じ順序で構築してたどる。
  [3 プロセスずつ](controls.sh)で、組の大きさ、予熱、本測定と集計方法は Yuami と同じ。
  答えの照合と出力は計時外。Yuami の計時には出力バッファへの書き込みも含まれる。
  Python は組、Node はオブジェクト、Yuami は列挙型を使う。
- [頻度表](../2026-12-30-architecture-trials/map/words.py) は 4,096 語を分割して数え、
  すべてのキーの `長さ × 件数²` を足す。入力ファイルの読み込みは含めない。
  各言語内で予熱 2 回と本測定 4 回。順序を入れ替えた 3 周で各プロセスの中央値を集約する。
  Yuami の計時には `say` の出力も含む。
- [日常例](../2026-12-30-ssa-adoption/interleave.py) は 24 回で 1 組、予熱 2 組と本測定 8 組、
  計 4 セッション。[集計](../2026-12-30-ssa-sequences/daily.py) では各セッション内で
  16 本の新旧の時間比の幾何平均を取り、その中央値を使う。
- [Callgrind](instructions.sh) は 1 回予熱し、2 回目の実行を囲む関数と子呼び出しの
  命令数を集計する。経過時間には換算しない。

[サイズの追試](sizes.py) は 6 回の走査を固定して節数を変える。同じ二つの計算の
2,047 節で時間の縮み方が大きく違ったため追加した。[短い入力](short.sh)とともに
13 本ずつ、同じ実行器で計測した。

一次計測のまとめは [13 本](initial/paired.txt)、[短い入力](initial/short.txt)、
[節数を変えた版](initial/sizes.txt)、[日常例](initial/daily.txt)。
最終計測では [共通の入力集合](combined.py) に 3 組の 13 本と日常例 16 本を集めた。
日常例も含む 55 本すべてを、13 本のときと同じ 16 回 × 6 組 × 3 セッションで測った。
[最終計測の全組](combined.csv) と [集計](combined.txt) の `plain` と `jit` は終端判定を加えた版を指す。
両計測とも基準版と交互に実行した。時間帯の異なる新旧の生の時間差は使わない。

## 検算

[手順](../2026-12-30-map-and-text/check.sh) は 4 構成のそれぞれで [80 本](outputs.tsv) を
Script、通常レジスタ、観測用レジスタで実行して出力とエラーを比較する。さらに構成間も
比較し、すべて一致した。[小さな例](trees.py)、[更新失敗](prepare.py) と
[従来の 54 本](../2026-12-30-map-and-text/prepare.py)を合わせた 67 本は
深さ制限 0〜9、12、16 の計 804 件で同じ結果になった。独立に求めた期待値のある
43 本は CLI の出力も照合した。新版の [Playground](../2026-12-30-map-and-text/play.cjs)
では Wasm の `run` と `rerun` の両方で 78 本の出力と 2 本のエラー文言を検査した。

[RecursiveFrames](../../../lean/Yulang/RecursiveFrames.lean) は `lake build --wfail`、
`lake env lean --trust=0 Audit.lean`、CI の 24 実行例を検査した。`stack`、`replay`、
`dispatch_exact` は `propext`、`InOrder.derive`、`InOrder.run_order`、`InOrder.order` は
`propext` と `Quot.sound` に依存する。対象は検査に成功した各動作の正しさを仮定した
実行と、純粋な関数を使った木の畳み込み。Rust の変換の正しさはこの証明に含まれない。

## 実行器の回帰

最終版で次を検査した。

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `cargo check -p yu-core --no-default-features`、`cargo check -p yu-core --features ssa`。
- `cargo test -p yu-core --features syntax,pdf` の `cli_cps`、`cps_runtime`、
  `script_arrays`、`script_casts`、`script_handler_state`、`script_list_ports`、
  `script_list_view`、`script_lists`、`script_msplit`、`script_nested_columns`、
  `script_order`、`script_patterns`、`script_reference_annotations`、
  `script_resumed_hygiene`、`script_rows`、`script_text` の 16 ターゲットで計 2,656 件。
- `syntax,pdf,jit` で `cps_runtime`、`script_handler_state`、`script_resumed_hygiene` の 727 件。
  通常版のライブラリテストで `machine` の `walk`、`comparison`、`ordered`、`lines`、
  `transfer`、`value` の `block` と `text`、`primitive::fields` の 40 件。
  [走査のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/walk/tests.rs)
  では、高速な経路を選んだ回数も調べた。保護された関数、捕捉された別の関数、単位値、
  継続の複数回再開、状態更新の破棄、深さの制限と、32,768 節を持つ値の解放を含む。
- 構成によって組版関連の `Priced` と `letter` に既存の未使用の警告が残る。
  全ワークスペースの全テスト、ブラウザの画面、組版速度は対象外。

## 計測枠

[計測区間と終了コード](meter.tsv) の合計は 479.10 秒。上限 720 秒に対し、
計時用のスクリプト、起動と一部のリンクも含めた。処理系のビルド、非計時の検算を除く。
計測対象のプロセスは、他言語の木 6、頻度表 90、一次計測の 13 本 3 組で 36、
一次計測の日常例 16、最終計測 12、Callgrind は 6 本を 3 構成と口座更新を 2 構成で計 20。
合計 180 で計画の上限と一致する。
