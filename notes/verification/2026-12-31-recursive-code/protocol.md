# 計測と検算の手順

[計画](plan.md)・[結果](README.md)。Linux x86-64、Intel Core i7-12700、rustc 1.100.1、
Python 3.14.4、Node 26.14.0、Valgrind 3.26.0。`Cargo.lock` 固定の release、`syntax,pdf,jit`。
基準は `f0cd6af727`。同じ版に `4b6bedcd0e` から `cdb8b532da` までの `crates/yu-core/src` の変更を適用したものと比べた。
依存は再利用し、yu-core は構成別にクリーンビルドした。計時は論理 CPU 6 に固定した。
ほかのビルドと検査が並行している。

[一括手順](replay.sh) ではリポジトリのルートから新しい出力先を指定する。

```bash
bash notes/verification/2026-12-31-recursive-code/replay.sh /tmp/yuami-recursive-code 6
```

[リンク](../2026-12-30-map-and-text/link.sh) は CLI と同じアロケータを使う。
複数の mimalloc が残るビルド先では `MIMALLOC` に `libmimalloc-f291bfb0a7413c49.rlib` の
パスを指定した。日常例の入力は `V2/ev` がある場合に実行する。`V2` の既定値は
`~/.cache/yuami-bench-2026-12-30/v2`。Wasm は `wasm32-unknown-unknown` と
wasm-bindgen-cli 0.2.130 を使った。

## 何を測ったか

- [実行器](../2026-12-30-map-and-text/driver.rs) は CLI の `RunInput` を使用する。
  ファイルの読み込み、型検査、レジスタ命令の生成は計時外。各入力のセッション中は
  コンパイル済みプログラムを保持し、毎回新しい VM で木の構築から出力バッファへの書き込みまでを測る。
  実行中に起きる走査の変換と機械語の生成は計時に含む。
- [計測と集計](measure.py) は新旧 2 プロセスで 4 回ずつ順序を反転して 16 回を 1 組とする。
  1 組目は予熱、続く 6 組が本測定。起動し直して計 3 セッション。全実行の結果を照合する。
  `old_ms`、`new_ms` は組内、セッション内、全体の順に中央値を取る。
  `speedup` はこの二つの値の比（旧 / 新）。範囲はセッション内の新旧の組で求めた比の範囲。
  `first_*` は最初の実行の中央値、`total_speedup` は予熱を含む 112 回分の合計時間の
  中央値の比、`cpu_speedup` はプロセス CPU 時間で求めた本測定の倍率。
  集計末尾の 3 行は予熱後、112 回合計、初回について、各セッションごとに入力別の
  旧 / 新の比を幾何平均した値。
- [主な 13 本](../2026-12-31-recursive-callbacks/cases.py) は前回と同じ入力。
  7 節を 512 回、31 節を 32 回たどる場合と、鎖、式、2,047 節の木を含む。
  [追加の 12 本](stress.py) は原則 127 節を 160 回。関数の交替は 320 回。
  二重の要求、打ち切り時の状態、桁あふれ、左に偏った木、共有した子、部分適用、浮動小数点数、
  剰余、参照の別名、末尾での引数交換を含む。[短い 13 本](../2026-12-31-tree-folds/prepare.py) と
  [日常例 16 本](../2026-12-30-ssa/controls.py) は別に計測する。
- [Python と Node](../2026-12-31-recursive-callbacks/reference.sh) は同じ訪問順で関数を渡す。
  状態を変数で、打ち切りを例外で表す。各 3 プロセス、予熱 16 回、本測定 6 組 × 16 回。
  出力と検算を除く。別の時間帯の測定のため、小差の順位は決めない。
- [経路の検査](probe.rs) では、主な 13 本と追加の 12 本をそれぞれ 112 回実行し、
  毎回の答えと、解釈と機械語の両方を合わせた完了分の走査命令数が初回と一致するかを検査する。
  最初に生成した回、生成回数と生成時間、コードのバイト数は全 112 回を対象にする。
  `cold_calls` は 1 回目、以降の欄は 112 回目に機械語で完了した走査数と命令数、再開数、
  打ち切り数と、機械語の試行に失敗して解釈に戻った回数、解釈で完了した走査の命令数。
  変換条件を満たさず試行しないものは数えない。

## 一次計測

`FIRST=1` を付けると、初版 `4b6bedcd0e` までの差分で検査できる。
[初版の経路の検査](first/probe.rs) は 17 回目までを対象にした。[主な入力](first/main.txt)、
[追加](first/stress.txt)、[短い入力](first/short.txt)、[日常例](first/daily.txt) の結果、
[他言語](first/reference.txt) と [経路](first/probe.tsv) を保存した。
初版では小数の計算が走査に変換されず、いくつかの入力で初回の生成費用が目立った。
そのため関数に付いた数値の型情報と短い走査の切り替えを再検討し、構成子の連続照合をまとめた。
各計測では同じ基準と交互に実行した。時間帯が異なる初版と二次計測版の生の時間は直接比較しない。

## 検査範囲

[出力](outputs.tsv) は既存の 45 本と追加の 12 本について、JIT 版の新旧ともに
[検査手順](../2026-12-30-map-and-text/check.sh) で比較した。Script、レジスタ実行、
観測付き実行の結果を照合し、CLI の出力も生成時に独立に求めた値と比較した。
このうち 44 本は、深さ制限 0〜9、12、16 の 528 条件でエラーも含めて比較した。
[Playground](../2026-12-30-map-and-text/play.cjs) は Wasm で `run` と `rerun` の双方を
照合した。Wasm では Cranelift の生成コードは動作しない。

[走査の JIT テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/walk/tests/compiled.rs)
では、未生成の状態、強制的に生成した直後、再利用した後を比較した。深さを変えた場合、
複数の戻り先、引数や外部の状態、応答、途中の打ち切り、桁あふれ、数値の幅の選択と
保存領域を使い切った場合を含む。実行回数も検査し、答えが同じでも機械語を
通らずに終わった場合を区別した。

[NativeFrames](../../../lean/Yulang/NativeFrames.lean) を加え、`lake build --wfail`、
`lake env lean --trust=0 Audit.lean` と CI の 24 実行例を検査した。`bounded`、`entry`、
`dispatch_exact`、`dispatch_cut`、`handler_order`、`handler_capacity`、`handler_complete` は
`propext` と `Quot.sound` に依存する。保存した情報の復元と各動作の意味を仮定した
対応であり、Rust のメモリ安全性や機械語の生成までを証明するものではない。

## 実装の検査

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `cargo check -p yu-core --no-default-features`、`cargo check -p yu-core --features ssa` が通った。
- `cargo test -p yu-core --features syntax,pdf` で `cli_cps`、`cps_runtime`、
  `script_arrays`、`script_casts`、`script_handler_state`、`script_list_ports`、
  `script_list_view`、`script_lists`、`script_msplit`、`script_nested_columns`、
  `script_order`、`script_patterns`、`script_reference_annotations`、
  `script_resumed_hygiene`、`script_rows`、`script_text` の 16 ターゲット、計 2,663 件が通った。
  ライブラリテストでは `machine` の `walk`、`comparison`、`ordered`、`lines`、
  `transfer`、`value` の `block` と `text`、`primitive::fields`、`program::image` の 53 件が通った。
- `syntax,pdf,jit` では `cps_runtime`、`script_handler_state`、`script_resumed_hygiene` の
  727 件と、ライブラリテストの `cps::program::machine::walk::tests` の 20 件が通った。
  [継続の検査](../2026-12-18-resumptions/run.py) は 592 組すべて一致した。
- Playground の Wasm は Node から実行し、57 本で初回と再実行の答えが一致した。
  ワークスペースの全テスト、ブラウザの画面、組版速度の検証は含まない。
  組版に関係する `Priced` と `letter` に既存の未使用の警告がある。

## 統合時の検査

計時後に `d4f8655837` に載せ直した。上記の 2 コミットから取り出した Rust の差分が、
計測した差分とバイト単位で一致することを確認した。載せ直した版で
`syntax,pdf,jit` の `cps_runtime`、`script_handler_state`、`script_modules`、
`script_resumed_hygiene`、`script_rows` の 2,101 件が通った。
Lean のビルド、公理監査と 24 実行例もこの版で再検査した。

計測後に追加した[深い木の判定](README.md#深い木の扱い)は次のテストで検査する。
`replay.sh` が計測する差分には含めていない。

```bash
cargo test -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine::walk::tests
```

この 21 件と、整形、依存グラフ、ワークスペースの検査が通った。
左に 31 節続く入力では生成し機械語で完了した。
32 節、127 節ではそれぞれ 512 回繰り返しても生成は 0 回、試行の失敗も 0 回で、
報告された解釈の命令数は生成の基準を超え、毎回の和が期待値に一致した。
この修正後の版では、計時と全統合テストの再実行は行っていない。

## 計測枠

[計測区間と終了コード](meter.tsv) の合計は 119.86 秒。初版と二次計測版それぞれで、
4 系列を新旧 2 プロセスずつ 3 セッション、Python と Node を計 6 プロセス、
経路の検査を 1 プロセスで実行した。2 版で計 62 プロセス、口座の更新の
[命令数の検査](bank.sh) を加えて計 64 プロセス。計画の上限は 600 秒、64 プロセス。
集計と一部のリンクを含み、処理系のビルドおよび計時しない検算は除いた。
