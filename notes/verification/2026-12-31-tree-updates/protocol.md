# 計測と検証の手順

[結果](README.md)・[計測前の判断](plan.md)・[実装の設計](../../design/2026-12-30-continuation-arguments.md#木を構築する畳み込み)

## 再現

リポジトリのルートから空いている論理 CPU と未使用の出力先を指定する。
[再現用スクリプト](replay.sh)は途中のソースとビルド用の領域を最後に削除する。

```bash
bash notes/verification/2026-12-31-tree-updates/replay.sh /tmp/yuami-trees 6
```

- WSL2 Linux x86-64、Core i7-12700、rustc 1.100.1、Python 3.14.4、
  Node 26.14.0、OCaml 4.14.2、Valgrind 3.26.0。別のビルドも並行していた。
- `prior` は前々版 `20fd16827a`、`base` は前回の反映後の `a208d80d17`。
  `jit` は `base` に `8e36de9097~4..8e36de9097` の `crates/yu-core/src` の
  変更を適用したもの。3 版とも `cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
  実測は依存先を再利用し、各版で yu-core をクリーンビルドした。
  リンク時に `MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を指定した。
  新版のビルド開始後に加えた作業領域の境目のテスト 1 件だけが再構成ソースとの差であり、
  このファイルは `cfg(test)` でのみ含まれる。実測の実行コードのソースは一致した。
- [共通のドライバ](../2026-12-30-map-and-text/driver.rs)は各プログラムを一度用意し、
  反復ごとに新しい VM でデータ作成から結果のバッファへの出力までを実行する。
  読み込み、構文解析、型検査、レジスタ命令への変換、プロセス起動は含めない。
  ディスクキャッシュは無効。実行中の機械語生成は含む。今回の更新は JIT のない構成でも
  使うレジスタ評価器の処理である。
- [入力の生成](prepare.py)には[日常例の二分探索木](../2026-12-31-call-windows/daily/bst.yu)と
  [辞書の比較](../2026-12-30-map-and-text/prepare.py)を使った。
  `build` は根のキーだけを出力し、`bst` は木を順にたどった検算値を出力する。
  `walks` は同じ走査を 6 回行う。いずれも 2,000 件の挿入、実行後の解放を含む。
  `shared` は途中の 1,000 件の版と最終版の両方を読む。`direct` はキーのリストを
  作って挿入関数を直接渡し、`repeat` は 97 キーの重複を含む。
  辞書の 1,021 件は同じ順で挿入し、`replace` は 2,048 回の置換、`remove` は 511 回の削除の後に
  新旧両方を集計する。`probe` は構築後に 16,384 回検索する。語数はすべて 4,096 で、
  空白での分割から出現回数の二乗とキーの長さの積の合計までを含む。
- [木の比較](trees.py)は[既存の計測器](../2026-12-30-map-and-text/paired.py)を使い、
  [日常例](../2026-12-31-recursive-code/measure.py)と同じく、CPU 6 に固定した新旧プロセスで
  4 回ずつ交互に実行する。16 回予熱し、続く 16 回ずつ 6 組の中央値を取り、
  組の中央値をセッションの値とする。新たなプロセスで計 3 セッション実施し、その中央値を表示する。
  各回で出力を照合した。[前回の再検査](previous.csv)と[木の比較](trees.csv)は計測対象の
  各組の中央値だけを保存し、[日常例](daily.csv)は予熱の組も保存した。
  [前回の集計](previous.txt)と[木の集計](trees.txt)の比は新版÷旧版、
  [日常例の集計](daily.txt)の倍率は旧版÷新版で、いずれもセッション内の比の範囲を併記した。
- [Python](../2026-12-31-call-windows/peers.py) と [Node](../2026-12-31-call-windows/peers.cjs) も
  更新経路の親を作り直す永続的な二分探索木である。[OCaml](ordered.ml) では同じ二分探索木と、
  標準の `Map.Make` による永続辞書を使った。辞書の内部表現と平衡を保つ規則は言語ごとに異なる。
  計測中に結果の出力は含めない。反復数・集計は Yuami と同じで、各回で出力を照合した。
  [Python と Node の各回](peers.csv)・[集計](peers.txt)、
  [OCaml の各回](ordered.csv)・[集計](ordered.txt)も参照。
- [命令の集計](count.sh)では各版・各入力で同じプログラムを 2 回実行した。
  [抽出](instructions.py)は Callgrind の `--inclusive=yes` の値を使用する。
  [命令数](instructions.tsv)の `execute` は通常 VM の 2 回分の合計で、起動とコンパイルを除く。
  他の列はその内部の関数の値で、入れ子を重複して数えるため合計しない。
  `-` は対応する独立したシンボルがない場合を含む。

## 追試と実行件数

- [追試](recheck.py)では実行 1 回ごとに順序を反転した。16 回予熱後、16 回ずつ 16 組。
  [組ごとの記録](recheck.csv)と[集計](recheck.txt)の倍率は旧版÷新版。
  `q1`、`median`、`q3` は各組のペア内の倍率の中央値を集めた四分位数。
  ナップサックとログは [Callgrind](offpath.tsv) でも調べた。
- 計測に使ったプロセスは計 43 個。命令数 14、前回の再検査 6、木 6、日常例 6、
  Python と Node 計 6、OCaml 3、追試 2。[実時間の合計](meter.tsv)は 143.08 秒。
  複数プロセスを交互実行する場合は一連の測定器全体の経過時間を数えた。
  計測枠にはコンパイルと計時しない検算を含めない。すべての Yuami の時間比較は
  レジスタ実行で、予熱も含めて前回の再検査 2,016 回、木 9,408 回、日常例 10,752 回、
  追試 2,720 回の出力が一致した。

## 正しさ

- [照合器](../2026-12-30-indexed-sums/check.rs)で木と辞書の 14 本、既存の 54 本、
  [今回の変形例](variants.py) 54 本の [全出力とエラー](answers.tsv) を調べた。
  Script、通常 VM、観測 VM と新旧の間で差はなかった。変形例には空の入力、長さ 3 と 4、
  同じキー、逆順、枝ごとに異なる構築子、途中の出力、整数の桁あふれ、256 辺の前後を含む。
  [深さの照合器](../2026-12-30-everyday-integration/depth.rs)で新版の変形例と辞書の計 56 本を
  深さ 0–9、12、16 で検査し、[成功 366 件、Depth 306 件](depth.tsv) について
  通常 VM と観測 VM で出力と失敗が一致した。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib 'cps::program::machine::' -- --test-threads=2`
  の 245 件が通った。再帰の集約を行った回数と単独の更新回数を区別した。
  173 要素の構築とその後の 3 回の更新では、従来の単独の更新 176 回に代わり、
  1 回の畳み込みと 3 回の更新を検査する。出力の比較は従来通りである。
  辞書では昇順・降順の直接挿入との構造の照合、未更新の枝の共有、32,705 節での区切りと
  その後の失敗を検査した。`cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- machine::rebuild:: machine::ordered:: --test-threads=2`
  の 20 件も通った。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2`
  が各 704、18、30、11 件成功した。計測に使った release ライブラリでも
  [cps_runtime の再実行](../2026-12-31-jit-creation/release.sh)で 704 件が通った。
- `lean/` で `lean --trust=0 ../notes/verification/2026-12-31-tree-updates/PrivateTree.lean` が成功した。
  [単独の補題](PrivateTree.lean)の `#print axioms` の結果は
  `Yulang.PrivateTree.path` と `success` が `propext`、`publish` が `propext` と `Quot.sound`。
  各段の検査と呼び出しの対応を仮定する。Rust の実装全体の証明や Lean 全体の検査は含めない。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked -j2`
  が通った。組版の `Priced` と `letter` に既存の警告がある。
  再現スクリプトは構文、入力生成、ソースの再構成、記録からの再集計を検査した。
  スクリプト全体の再走、ワークスペース全体のテスト、Wasm 実行、JIT 無効版の時間比較は行っていない。
