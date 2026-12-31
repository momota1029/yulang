# 再現方法と検査範囲

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#検査済みの等差数列を組として読む)

## 再現方法

Linux で履歴を含むチェックアウトから、未使用の出力先と論理 CPU 番号を指定する。
Rust、OCaml のネイティブコンパイラ、Python 3、Valgrind、GNU time、ripgrep を使う。
[再現スクリプト](replay.sh)はビルドごとに対応するドライバをリンクし、
[比較](measure.sh)を実行する。途中のソースとビルドは最後に削除する。

```bash
bash notes/verification/2026-12-31-pair-series/replay.sh /tmp/yuami-pairs 6
```

| 版 | 実行系の取得元 | 比較対象 |
| --- | --- | --- |
| 旧版 | `ee31022c3b` | [前回](../2026-12-31-branch-rows/README.md)の先端 |
| 中間版 | `e9e12e3c03` | 組を初項・増分・最後の商または剰余で保持 |
| 新版 | `e8ca5facfa` | 短い列の切り出し、最初の直接実行、状態のリストに対する添字読み取りを追加 |

初回と予熱後の比較は、すべて旧版のフロントエンドにそろえた。
計測後の並行変更の取り込みに伴い、再現時は旧版のソースに表のコミットから
`cps/program.rs` と `program` 内の `machine` と `value` のみを重ねる。
復元後の `script/cps` が両版とも計測時のものに一致することを照合した。
付属の組の回帰テストは両段階で新版と同じ入力を使う。

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定。Rust 1.100.1、
OCaml 4.14.2、Python 3.14.4。ほかのビルドと並行した。
`cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib` と
mimalloc を使用。実測時は旧版に前回の release ライブラリを再利用した。
ドライバの `base` と `jit` は比較する二つの版で、いずれも JIT 有効。
中間版と新版をそれぞれ同じ旧版と交互に測る。中間版を比較する表での `jit` は中間版。
`compact` は 3 版を区別する場合の中間版を示す。

## 時間に含めた処理

- [初回](../2026-12-31-branch-rows/compare.py)は各 7 回を 3 セッション。
  [新しいプログラムとスレッド](../2026-12-31-first-traversal/cold.rs)を毎回用意し、
  生成済みの機械語や計画を引き継がない。機械語の生成・再利用・実行件数がすべて 0 で
  あることを別実行で検査する。両言語で 4,096 組の生成から出力文字列までを含む。
  Yuami は VM の作成と解放を含め、起動、型検査、レジスタ命令への変換、
  スレッドの作成を除く。OCaml は各計測前の GC とコンパイルを除く。
  [入力と順序](../2026-12-31-branch-rows/protocol.md)は前回と同じ。
- [予熱後](../2026-12-31-pair-traversals/compare.py)は各 16 回予熱し、16 回ずつ 6 組、
  3 セッション。OCaml の出力文字列への変換は計時外。日常例も同じ回数で、
  同一の [16 本](../2026-12-31-recursive-code/measure.py)を実行する。
  各測定で出力を照合する。両方の比較を再び行い、変動の大きさも残した。
- [切り分け](probe.rs)では、各回新しいスレッドで、同じ 64 KiB の容量の予約、
  4 KiB ごとに最初の組への書き込み、4,096 組の計算と書き込み、解放を先に行った場合と、
  すぐに VM を実行した場合を比べる。各 7 回、3 セッション。予約などの 3 区間は
  **独立した Rust の対照**で、VM の内訳を直接測った値ではない。その後の実行時間は
  領域が実際に再利用されたかを保証しない。版ごとに別の時間帯で測ったため、
  版を交互に測った値に比べ並行負荷の影響を受ける。[集計](probe.py)はセッションごとの
  中央値から中央値・最小値・最大値を求める。
- [生成と長さの交互比較](producer.py)では初回計測と同じ順序を使い、
  OCaml の代わりに中間版を加える。出力が長さだけの場合も、生成した全項の
  検査条件は維持する。3 版の実時間を比べ、同一セッションの旧版÷新版を集計する。
- [追加走査](revisit.py)は 3 版を交互に測る。1 走査は和、3 走査は和・積和・和。
  各 7 回の中央値の差をセッションごとに求め、3 セッションの中央値と範囲を示す。
  差には追加の走査の準備も含む。どの比較でも出力と成功を検査する。

## 時間から分けた検査

- [実行経路](../2026-12-31-pair-traversals/steps.rs)は 16 回予熱してから調べる。
  幅優先探索は厳格なドライバが未使用の `use std::time::*` を受け付けないため、
  この統計だけ先頭の 1 行を除いた。時間と命令数は元のプログラムを使用する。
- [実行命令](../2026-12-30-architecture-trials/count.rs)は Callgrind で数えた。
  1 回目と 2 回目の答えがともに 24,360 であることを検査する。
  [抜粋](counts.py)の `second_run_instructions` は 2 回目の全命令数。
  個別の関数は VM の実行ループからの直接呼び出しについて 2 回分を合算した。
  インライン化によってもこの回数は変わる。Callgrind での経過時間は速度の根拠にしない。
- [確保](../2026-12-31-node-storage/alloc.rs)は予熱を外し、事前の観測実行の代わりに
  入力と対になる期待値を読む。システムアロケータへ転送する計数器で、新版の各プログラムの
  初回を計測する。再確保は新しいサイズで数える。ピークは実行前からの生存量の増分。
  既存のスレッドを使うので、初回の時間比較と条件が異なる。
- [3 経路の出力](../2026-12-30-indexed-sums/check.rs)は Script、通常実行、観測実行で
  [前回の 62 本](../2026-12-31-branch-rows/protocol.md#検査)を照合する。
  [深さを変えた比較](../2026-12-30-everyday-integration/depth.rs)は
  [前回の成功とエラー](../2026-12-31-branch-rows/depth.tsv)も照合する。

## 回帰検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-pair-series/Series.lean)
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- 'machine::ssa::portable::block::' 'machine::ordered::' 'machine::state::tests::' 'program::value::packed::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
```

[Series.lean](Series.lean) は `safeAt` と `rebase` が `propext` と `Quot.sound`、
`exactAt` と `slice` がそれらに加えて `Classical.choice` に依存する。
定数除算・剰余の例外条件と各項の範囲、64 ビットでの値の復元、切り出し、
分子の初項を区間の先頭に移す場合を扱う。式の検出、破棄される中間項の検査、
Rust と機械語への対応はこの補題の範囲に含めない。

書式、依存グラフ、ワークスペースの検査は成功した。ワークスペース検査では
組版の `Priced` と `letter` に既存の未使用警告が 2 件出た。
中間版で状態の検査を含めずに単体 32 件、新版で該当する 34 件と、
範囲を広げた単体 295 件、JIT 無効の組のテスト 30 件を確認した。
JIT 有効で実行系 742 件と関連する 11、18、30 件が通った。
測定した中間版と新版の release ライブラリに[直接リンク](../2026-12-31-jit-creation/release.sh)
した実行系 742 件も両版で合格した。62 本の出力、深さを変えた 528 通りの成否は
旧版と一致した。[計画と機械語の再利用](heat.rs)は、剰余のある生成例を 11 回、
続いて同じスレッドで新しいプログラムを 1 回実行して検査した。
Wasm の実行、全機能のテスト、Lean プロジェクト全体の検証は行っていない。

## 計測枠

[本測定](meter.tsv)・[中間版](middle/meter.tsv)・[追試](recheck/meter.tsv)を合わせて
時間または確保を測った処理系は計 109 プロセス。切り分け 9、初回 27、予熱後 18、
日常例 18、分岐・保持・追加の各 6、再読 9、生成の交互比較 9、確保 1。
比較スクリプトと確保集計の実時間の合計は 27.67 秒。コンパイル、検算と
Callgrind で命令を数えた 2 プロセスの時間は別とした。

## 最新の main との結合

計測中に進んだ `cb4276bf57` に同じ差分を載せ直して検査した。上記の JIT 有効の
実行系と関連テストは `-j4` で 748、11、18、30 件が通った。
`cargo fmt --check`、`cargo xtask check-graph` と
`cargo check --workspace --offline --locked -j3` も通った。
組版の未使用警告 2 件は同じ。並行して追加されたフロントエンドの変更を
含む版での時間は測っていない。
