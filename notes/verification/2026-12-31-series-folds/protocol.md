# 組の列の集計を比べる条件

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#組の列を行番号と商の和で集計する)

## 再現

履歴を含むチェックアウトから、未使用の出力先と CPU 番号を指定する。Linux の
Rust、OCaml、Python 3、Valgrind、GNU time と ripgrep を使う。
[再現用スクリプト](replay.sh)は旧版と対象の版を取り出し、ビルドと検査、計時を行う。
作業用のソースとビルドは終了時に削除する。2 行は順に実行する。

```bash
bash notes/verification/2026-12-31-series-folds/replay.sh /tmp/yuami-moments 6 moments
bash notes/verification/2026-12-31-series-folds/replay.sh /tmp/yuami-cursor 6 cursor
```

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定。Rust 1.100.1、
OCaml 4.14.2、Python 3.14.4。実行時間は mimalloc を使用し、
`cargo build --release --offline --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
他のビルドと並行した。旧版 `e26beed4b1` の同じ実行ファイルを両比較に使った。
表と生データの `base` は旧版、`jit` は比較対象。両方で JIT を有効にした。
`moments` は `27c43678fe`、`cursor` は `57488da6cf`。それぞれの版と旧版を交互に測った。
別々の時間帯に得た 2 版の時間同士から改善率を求めない。

## 計時範囲

- [初回の 12 例](../2026-12-31-pair-traversals/prepare.py)は 4,096 組を生成し、
  読み出し、出力文字列を作るまで。Yuami は VM の作成と解放も含む。
  プロセスの起動、型検査、コンパイルは含めない。毎回
  [新しいプログラムとスレッド](../2026-12-31-first-traversal/cold.rs)で実行し、
  別の検査で機械語の生成・再利用・実行がすべて 0 であることを確認する。
  OCaml は各回の直前の GC を除外する。[比較器](../2026-12-31-branch-rows/compare.py)は
  順番を入れ替え、予熱なしで各 7 回、3 セッション。出力も毎回照合する。
  追加で同じ比較を 1 回行った。
- 各セッションで実時間と CPU 時間の中央値を処理系ごとに取り、3 セッションの
  中央値と範囲を載せた。倍率は同一セッションの中央値の比から求める。
  各セッションで 12 本の比の幾何平均を取り、その中央値で全体を比べる。
  [対照](control.py)は入力を替えて同じ件数、同じ回数で 2 版を交互に実行する。
  こちらも全行の正解を使う。符号が変わるときの剰余は分子と同符号とした。
- [予熱後の 12 例](../2026-12-31-pair-traversals/compare.py)と
  [日常例 16 本](../2026-12-31-recursive-code/measure.py)は各 16 回予熱し、16 回を 6 組、
  3 セッション。予熱後の比較では OCaml の出力文字列化を計時しない。
  [実行統計](../2026-12-31-pair-traversals/steps.rs)の反復数は論理的な行数。
- [Callgrind](../2026-12-30-architecture-trials/count.rs) は同じプログラムを
  2 回実行し、両方の答えを照合する。[命令数](counts.py)は
  `second_run` が 2 回目の VM 実行全体、`portable_both_runs` が 2 回分の
  `portable::run` の合計。各値は呼び出した関数の処理も含む。
  ここでは時間を比較しない。

## 回帰検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-series-folds/Moments.lean)
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-series-folds/Residue.lean)
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- 'machine::ssa::portable::block::' 'program::value::packed::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
```

[Moments.lean](Moments.lean) の 5 定理は `propext` と `Quot.sound` に依存する。
[Residue.lean](Residue.lean) の 3 定理はこれに加えて `Classical.choice` を使う。
Rust の実装、集計の漸化式全体を証明したものではない。商に関する 6 種の和を
小さい値の 26,208 通りと大きい値を含む 7 通りで直接計算と照合した。
個々の行の演算、符号を持つ列、切り出し、捕捉した値と初期値の変更、
途中の桁あふれ、捨てられる演算の検査も含む。

[3 経路の出力](../2026-12-30-indexed-sums/check.rs)は Script、通常実行、
観測実行で計 62 本を照合し、[深さを変えた検査](../2026-12-30-everyday-integration/depth.rs)で
528 通りの成否を[以前の結果](../2026-12-31-branch-rows/depth.tsv)と照合した。
実測ライブラリに[直接リンク](release.sh)する回帰検査には `yu_syntax` も渡す。
実測時はビルドを共用したため、同じ依存関係の指紋を持つライブラリを
`YU_SYNTAX_RLIB` で指定した。再現時は一時ビルド内の 1 個を使う。

最終版では対象の単体 13 件と組の実行テスト 39 件、範囲を広げた単体 300 件、
実行系 750 件と関連 11、18、30 件が通った。JIT 無効では組のテスト 32 件が通った。
中間版は単体 12 件と 299 件、JIT 有効の上記の実行テストが通った。
直接リンクした release 版は両方で実行系 750 件が通った。
書式、依存グラフ、ワークスペースの検査も通った。依存グラフの検査は
以前のビルドが削除済みの作業場所を参照したため、専用の `CARGO_TARGET_DIR` で
`xtask` をビルドし直した。組版の `Priced` と `letter` の既存の未使用警告 2 件が残る。
Wasm 実行、全機能のテスト、Lean プロジェクト全体の検証は行っていない。

## 計測枠

[中間版との比較](middle/meter.tsv)と[最終版との比較](meter.tsv)はそれぞれ
初回と追試に各 9、予熱後に 9、日常例に 6、対照に 6、合わせて 78 プロセスを計時した。
比較器の合計実時間は 8.15 秒と 6.72 秒で計 14.87 秒。ビルド、時間を使わない検算と
Callgrind 6 プロセスは別に扱う。旧版の命令数の記録も両比較で再利用した。
