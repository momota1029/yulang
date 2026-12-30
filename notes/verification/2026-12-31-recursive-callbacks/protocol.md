# 計測と検算の手順

[計画](plan.md)・[結果](README.md)。Linux x86-64、Intel Core i7-12700、rustc 1.100.1、
Python 3.14.4、Node 26.14.0、Valgrind 3.26.0。
Cargo.lock 固定の release ビルドで、通常版は `syntax,pdf`、JIT 版は `syntax,pdf,jit`。
今回の走査は両方で同じ実行器を使う。計時は論理 CPU 6、Callgrind は CPU 4 に固定した。
ほかのビルドと検査が並行した。

基準は `d8aaa359e4`。同じ版に `bace8dd3d6` の Rust 変更を適用したものを新版とした。
ビルドでは依存を再利用し、構成ごとに yu-core をクリーンビルドした。
[一括手順](replay.sh) ではビルド先を分ける。リポジトリのルートで、新しい出力先を指定する。

```bash
bash notes/verification/2026-12-31-recursive-callbacks/replay.sh /tmp/yuami-recursive-callbacks 6 4
```

Wasm は `wasm32-unknown-unknown`、wasm-bindgen-cli 0.2.130 と Node を使う。
[計測用のリンク](../2026-12-30-map-and-text/link.sh) は CLI と同じアロケータを使う。
複数の mimalloc が残るビルド先では `MIMALLOC` に `libmimalloc-f291bfb0a7413c49.rlib` の
パスを指定した。日常例は `V2/ev` がある場合に実行する。`V2` の既定値は
`~/.cache/yuami-bench-2026-12-30/v2`。

## 計測の単位

- [実行器](../2026-12-30-map-and-text/driver.rs) は CLI と同じ `RunInput` を用意する。
  起動・入力の読み込み・コンパイルを除き、毎回新しい VM と出力バッファで最後の出力までを測る。
  コンパイル済みプログラムは同じ入力で使い続ける。
  走査の変換表もその間は残るため、予熱後の再利用を測っている。[計測](../2026-12-30-map-and-text/paired.py) は
  4 構成でそれぞれ 1 プロセスを保ち、4 回ずつ順序を反転して 16 回で 1 組とする。
  予熱 1 組と本測定 6 組で 1 セッション、全 3 セッション。組、セッション、全体の順に
  中央値を取る。時間比の範囲は対応するセッションごとの比から求める。
  `base` と `plain` が通常版の旧・新、`before` と `jit` が JIT 版の旧・新。
- [13 本](cases.py) は木の構築を含む。`capture`、`partial`、`switch`、`state` は
  7 節を 512 回たどる。順に捕捉値、部分適用の引数、関数本体、状態を毎回変える。
  `resume`、`tables`、`branch`、`cut`、`stop`、`twice` は 31 節を最大 32 回たどる。
  順に応答、別のハンドラとの交替、節と応答での分岐、途中終了、継続なし、節あたり 2 要求を扱う。
  [前回の生成器](../2026-12-31-tree-folds/trees.py) から `inorder`、`chain`、`expr`
  も加えた。[短い入力](../2026-12-31-tree-folds/prepare.py) 13 本は別に同じ手順で測った。
- [Python](reference.py) と [Node](reference.cjs) は同じ順に木を構築し、関数を渡してたどる。
  状態は外側の変数、打ち切りは例外で表す。一般的な効果ハンドラを実装する費用は含まない。
  [各 3 プロセス](reference.sh)で順番を変え、組の大きさ、予熱、本測定と集計方法を
  Yuami に合わせた。答えの照合と出力は計時外。Yuami は出力バッファへの書き込みも含む。
- [日常例](../2026-12-30-ssa-adoption/interleave.py) は 24 回で 1 組、予熱 2 組と本測定 8 組、
  計 4 セッション。[集計](../2026-12-30-ssa-sequences/daily.py) では各セッション内で
  16 本の新旧の時間比の幾何平均を取り、その中央値を使う。
- [Callgrind](instructions.sh) は 1 回予熱し、2 回目の実行を囲む関数と子呼び出しの
  命令数を集計する。経過時間には換算しない。

## 検算

[検査手順](../2026-12-30-map-and-text/check.sh) に従い、[45 本](outputs.tsv) で
Script、通常レジスタ、観測用レジスタの出力を照合した。通常版と JIT 版の新旧すべてで一致し、
独立に求めた答えと CLI の出力も一致した。小さな 32 本は深さ 0〜9、12、16 の 384 条件で
観測の有無と 4 構成の間でエラーも含めて照合した。[継続の比較](../2026-12-18-resumptions/run.py)
では新版の通常版で 592 組が一致した。

[走査のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/walk/tests.rs)
では、同じ入口で異なる関数やハンドラに切り替えるときの再利用回数、応答と打ち切りの回数、
二つの関数が共有する状態、桁あふれ後の再試行を調べた。実行前後の直列化結果は同じで、
復元後の最初の実行では変換を再利用せず、次の実行では再利用することを確かめた。

[RecursiveFrames](../../../lean/Yulang/RecursiveFrames.lean) は `lake build --wfail`、
`lake env lean --trust=0 Audit.lean` と CI の 24 実行例を検査した。追加した `cut_stack`、
`dispatch_cut`、`Handler.stopped`、`Handler.derive`、`Handler.refines` は `propext`、
`Handler.order` と `Handler.reuse` は `propext` と `Quot.sound` に依存する。
対象は条件を満たす命令と応答であり、Rust での命令変換、権限、参照の同一性や
キャッシュの実装が条件を満たすことは未証明である。

## 実装の検査

計測に使った版で次を検査した。

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `cargo check -p yu-core --no-default-features`、`cargo check -p yu-core --features ssa`。
- `cargo test -p yu-core --features syntax,pdf` の `cli_cps`、`cps_runtime`、
  `script_arrays`、`script_casts`、`script_handler_state`、`script_list_ports`、
  `script_list_view`、`script_lists`、`script_msplit`、`script_nested_columns`、
  `script_order`、`script_patterns`、`script_reference_annotations`、
  `script_resumed_hygiene`、`script_rows`、`script_text` の 16 ターゲット、計 2,656 件。
- `syntax,pdf,jit` の `cps_runtime`、`script_handler_state`、`script_resumed_hygiene` の 727 件。
  通常版のライブラリテストで `machine` の `walk`、`comparison`、`ordered`、`lines`、
  `transfer`、`value` の `block` と `text`、`primitive::fields`、`program::image` の 53 件。
- [Wasm の検査](../2026-12-30-map-and-text/play.cjs) で新しい版の Playground の
  `run` と `rerun` の両方について 45 本の出力が一致した。

`c93cff4b6b` に載せ直した後に整形、依存グラフ、ワークスペースの検査、上記のライブラリテスト
53 件、Lean のビルドと公理監査、24 実行例を再検査した。計時、Wasm、16 ターゲットと
JIT の回帰テストは載せ直す前の版についての結果である。

組版関連の `Priced` と `letter` に既存の未使用の警告がある。ワークスペースの全テスト、
ブラウザ画面と組版の速度は今回の対象外。

## 計測枠

[区間と終了コード](meter.tsv) の合計は 183.85 秒。計時用の処理系は本測定 12、
短い入力 12、日常例 16、Python と Node 計 6、命令数 12、[日常例の追加検査](check-daily.sh)
4 の合計 62 プロセス。計画の上限は 600 秒、64 プロセス。時間には集計と一部のリンクも含む。
処理系のビルドと非計時の検算は除く。
