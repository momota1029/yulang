# 入力、計測条件と検査

[結果](README.md)・[計画と追加調査](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#分岐で長さが変化する行)

## 再現方法

履歴を含むチェックアウトで、未使用の出力先と Linux の論理 CPU 番号を指定する。
[スクリプト](replay.sh)は対象版を 1 つ選び、旧版と同じ環境で比較する。
第 3 引数は `final`（既定）または `linear`。2 行を同時に実行すると CPU が競合する。

```bash
bash notes/verification/2026-12-31-branch-rows/replay.sh /tmp/yuami-branches 6 final
bash notes/verification/2026-12-31-branch-rows/replay.sh /tmp/yuami-linear 6 linear
```

旧版は `a966951022`。中間版は同じ版の `script/cps` を Git の木 `09621e1ecd`、
新版は `3844653ff3` に置き換えたもの。中間版には可変長リストとレコードの合流、
機械語を使う前の短い直線部分の処理が含まれる。新版はさらに比較と分岐を扱う。
計測時は[前回](../2026-12-31-first-traversal/protocol.md)の release ライブラリを旧版に
再利用した。ビルド後の変更はテストと記録だけ。計測器での `base` と `jit` は旧版と
比較対象を表し、どちらも JIT を有効にした。同じ旧版と交互に実行した値を比較する。
中間版と新版を直接交互に実行した測定ではない。

Linux x86-64、WSL2、Core i7-12700、CPU 6、Rust 1.100.1、OCaml 4.14.2、
Python 3.14.4。他のビルドと並行した。`cargo build --release --locked -p yu-core -j4
--features syntax,pdf,jit --lib` と mimalloc を使用。実時間には VM 作成、入力列の生成、
処理、出力バッファへの書き込み、VM 解放を含む。CLI 起動、入力ファイルの読み込み、
型検査、レジスタ命令への変換は含まない。出力は計時のたびに照合した。

## 初回を比べる条件

[比較器](compare.py) は[前回の 12 本](../2026-12-31-pair-traversals/prepare.py)を使う。
4,096 組の `((i*233) mod 1021, i+1)` を毎回作り直す。
[Yuami](../2026-12-31-first-traversal/cold.rs) は、各実行を新しいスレッドと新しい
プログラムで開始し、前の実行の SSA 計画や機械語を引き継がない。スレッドの作成と
プログラムのコンパイルは計時外。計測後の別実行で SSA の機械語の生成、再利用、
実行件数がすべて 0 であることを確認する。
[OCaml](peer.ml) は [List 版](../2026-12-31-pair-traversals/peer.ml)の計算を共有し、
各回の前に計時外で `Gc.full_major ()` を呼ぶ。入力生成から改行を含む出力文字列の
生成まで測る。時計は `Unix.gettimeofday` と `Sys.time` で分解能は µs 程度。
どちらも OS のページキャッシュやプロセス全体をリセットしていない。

各入力を予熱なしで 7 回ずつ 3 セッション。3 処理系の順列を入れ替え、21 回中
各処理系が先頭・中央・最後を各 7 回担当する。セッションごとの 7 回の中央値を取り、
その中央値と範囲を報告する。倍率と時間比は同じセッション内で計算してから中央値を取る。
全体の倍率・時間比はセッションごとに 12 本の幾何平均を取り、その中央値と範囲を使う。
[切り分け](parts.py)も同じ初回実行を使う。出力だけ、組を生成して長さを出す場合と
集計する場合は別プログラムのため、時間の差は処理の厳密な内訳を表さない。

## 予熱後の比較

[計測スクリプト](measure.sh)は、同じ論理 CPU に固定した別プロセスで入力順と
実行順を入れ替える。4 回ずつ交替し、各例で 16 回予熱してから 16 回を 6 組、
3 セッション。各組の中央値、セッションごとの中央値、その中央値の順に集計した。
[分岐の 12 本](branches.py)、[固定長などの 8 本](../2026-12-31-first-traversal/rows.py)、
[追加の 6 本](../2026-12-31-pair-traversals/paths.py)は `(i,i+1)` を 4,096 組使う。
それぞれの集計の比は新版÷旧版。結果表では各セッションの旧版÷新版を示す。

分岐のうち resume と cut は奇数の行でだけ整数の要求を送り、値とハンドラの状態を
更新する。通常は 1 要素、要求のある行は 2 要素。resume は全行の長さの和に最後の
状態を足す。cut は要求値が 2,048 に達した時点で打ち切り、それまでの状態を返す。
再開した値自体は[別のテスト](../../../crates/yu-core/tests/cps_runtime/ssa/branches.rs)で
全件を集計した。overflow は選択されない側で 64 ビットに収まらない式を含む。

[予熱後の OCaml 比較](../2026-12-31-pair-traversals/compare.py)は以前と同じく
OCaml の出力文字列化を除く。ここでの first は別入力から機械語を引き継げる。
[日常例 16 本](../2026-12-31-recursive-code/measure.py)は旧版÷新版。
[確保](../2026-12-31-node-storage/alloc.rs)は 16 回予熱後にシステムアロケータで
1 回数える。再確保は新しいサイズで 1 回とし、ピークは開始時からの生存バイト増分。
[SSA 反復数](../2026-12-31-pair-traversals/steps.rs)も計時とは別に測定した。

## 検査

[Script、通常実行、観測用実行](../2026-12-30-indexed-sums/check.rs)を照合した。
[従来の標準と縮小版 24 本](../2026-12-31-pair-traversals/answers.tsv)、
[追加の 6 本](../2026-12-31-pair-traversals/extra.tsv)、
[保持の 8 本](../2026-12-31-first-traversal/answers.tsv)、
[分岐の標準と 131 行の縮小版 24 本](answers.tsv)を含む。
[深さの上限を 12 通りに変えた検査](../2026-12-30-everyday-integration/depth.rs)
では、分岐の 24 本、保持の 8 本、従来の標準 12 本で通常と観測の成否と結果を比較する。

前回の 131 行で最後の行だけ幅が変わる例は、期待出力を維持した上で
[経路の期待値](../../../crates/yu-core/tests/cps_runtime/ssa/rows.rs)を
通常実行から SSA の 131 回に変更した。長さを含め 17 語必要な場合には
通常実行を維持することも検査した。
[Branches.lean](Branches.lean) の join_spec と nested は `propext` と
`Quot.sound` に依存する。整数のリストに対する分岐と復元を扱う。

[Edges.lean](Edges.lean) の snapshot、selected、publish は依存公理なし。
引数を転送する順序と、成功した場合に通常の呼び出しと一致するという条件を置く。
どちらのファイルも Rust の実装や JIT の機械語との対応は証明していない。

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-branch-rows/Branches.lean)
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-branch-rows/Edges.lean)
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- 'machine::ssa::portable::block::' 'machine::rebuild::' 'machine::ordered::' 'machine::walk::' 'program::value::node::' 'value::packed::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
```

中間版の JIT 有効時は単体テスト 291 件と実行系 739 件、JIT 無効時は単体テスト
59 件が通った。条件付きの要求への全応答を集計するケースを加えた。
新版で JIT 無効の組のテスト 29 件と、JIT 有効の単体テスト 293 件、実行系 740 件が通った。
関連の 11、18、30 件も通った。計測用の両段階の release ライブラリに
[直接リンク](../2026-12-31-jit-creation/release.sh)した実行系 740 件も通った。
62 本で 3 経路の出力が一致した。深さを変えた [528 通り](depth.tsv)では
成功 484 件とエラー 44 件が一致した。全機能のテスト、Wasm での実行、
Lean プロジェクト全体の検査は行っていない。

## 計測枠

[中間版](linear/meter.tsv)・[追試](linear/recheck/meter.tsv)と
[新版](meter.tsv)・[追試](recheck/meter.tsv)を合わせ、計時対象は 165 プロセス。
初回と予熱後の OCaml 比較は各 9、分岐、保持、追加、日常例は各 6。
追試では追加の 6 本を除いた。切り分けは各 3、確保の集計は旧版、中間版、新版で各 1。
比較スクリプトと確保集計の実時間の合計は 235.17 秒。コンパイルと計時しない検査は別。
再現スクリプトを 2 段階で別々に呼ぶ場合は、旧版の確保も 2 回測る。
