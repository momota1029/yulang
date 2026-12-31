# 構造体の列の更新を比較する手順

[比較計画](plan.md)・[結果](README.md)・[再現手順](replay.sh)

## 比較の条件

リポジトリのルートから、未使用の出力先と論理 CPU 番号を渡す。Linux で実行する。
比較用のソース、ビルド先とバイナリは終了時に削除する。

```bash
bash notes/verification/2026-12-31-row-updates/replay.sh /tmp/yuami-row-results 6
```

- 旧版は `5e2ab3dc03`。新版はそこに `727e1790aa~4..727e1790aa` の
  `crates/yu-core/src` の差分を当てたもの。再現用のソースと実際に使用したソースの
  一致を確認した。`cargo build --release --locked -p yu-core --features syntax,pdf,jit --lib` で
  両版の yu-core をクリーンビルドした。CSV の `base` と `jit` はどちらも JIT 有効である。
  実測の[リンク](../2026-12-30-map-and-text/link.sh)では、共用したビルド先の
  `libmimalloc-f291bfb0a7413c49.rlib` を `MIMALLOC` で指定した。
- WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6 に固定した。rustc 1.100.1、Python 3.14.4、
  Node 26.14.0。ほかのビルドと並行していた。ディスクキャッシュは無効にした。
  [実行用ドライバ](../2026-12-30-map-and-text/driver.rs)は各入力を一度だけ検査・変換し、
  実行ごとに新しい VM を使う。起動、ソースの読み込み、型検査、命令への変換は除外した。
  実行中の機械語生成、データの構築と検算結果のバッファへの出力は含む。
- [追加の 13 本](cases.py)と[日常例 16 本](../2026-12-31-call-windows/protocol.md)は
  [前回と同じ計時器](../2026-12-31-recursive-code/measure.py)を使った。
  各集合を独立に 3 セッション実行し、セッションごとに新旧各 1 プロセスを起動した。
  プロセス内で入力を切り替え、2 セッション目は入力順を反転した。4 回ずつ新旧を交互に実行し、
  16 回予熱、16 回ずつ 6 組の本測定を行った。[更新](main.csv)・[日常例](daily.csv)
  とも `group` が −1 の行が予熱。セッションごとに組の中央値の中央値を取り、3 セッションの
  中央値で比較する。`first` は予熱の先頭、`total` は予熱を含む全 112 回の合計、
  `cpu` はプロセス CPU 時間に基づく倍率。範囲はセッションごとの倍率の最小と最大を示す。
- 同じ形のループが一つのプロセスで生成済みの場合、次の入力の初回にも再利用できる。
  そのため別途、[振替の初回から 32 回目](series.py)を独立の新旧プロセスで 3 組計測した。
  [各実行の時間](series.csv)は予熱を除外せず、1 回ずつ交互に実行して先行する版も毎回入れ替えた。
- [Python](../2026-12-31-call-windows/peers.py) と [Node](../2026-12-31-call-windows/peers.cjs)
  でも同じ振替を行った。更新のたびに 2 件の名前付きタプル、または 2 件のオブジェクトを作り直す。
  実行ごとの出力時間を除いた。3 セッションで 16 回予熱、16 回ずつ 6 組。
  [生値](peers.csv)・[集計](peers.txt)に同時に測ったリスト追加と二分木も含む。
  言語ごとの表現や出力処理が異なるため処理系間の時間は目安とする。

## 実行経路を検査する方法

- [通常 VM と Script、観測 VM の照合](../2026-12-30-indexed-sums/check.rs)は
  [従来の 31 本](../2026-12-30-range-structure-updates/cases.py)と追加の 13 本で行う。
  観測 VM は各更新を個別に扱う。新旧の[境界例](boundary.tsv)と[追加例](cases.tsv)を照合する。
- [経路の採取](path.rs)では `evaluate_ssa` で通常の実行経路の `local_native_steps` を調べる。
  各プログラムで 12 回の結果が観測 VM と一致することを確認する。実行順はファイル名順。
  [旧版](path-base.tsv)と[新版](path-jit.tsv)の `run` は 0 始まり。
  `shared` と `long` は更新命令が同じであり、`shared` の先頭では既に生成した関数を使える。
- [更新途中の出力と打ち切り](leave.yu)は別プロセスで実行し、[旧版](exit-base.tsv)と
  [新版](exit-jit.tsv)を比較する。出力と終了時の状態から、最後の更新の脱落や重複が検出できる。
- [機械語の確認](code.sh)は Linux x86-64 の 3 項の行を扱う直接実行関数に限る。
  `nm -S -C` で見つけた関数の範囲を `objdump -Mintel -d` で調べ、
  直接の上限値 `0x3f`、`0x40` と、複数バイトをまとめて比較する `0x3fff`、`0x4000` に対する
  `cmp` を数える。命令の実行回数や全検査の数を表す指標ではない。

## 回帰検査と対象外の問題

- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine::lanes::stateful:: cps::program::machine::lanes::native::tests --test-threads=2`
  は 20 件が通った。[添字の検査](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/native/table/tests.rs)
  は 1〜4 項、重複する宛先、負の添字と大きい添字、2 件目での失敗を含む。
  別の入力で生成済みの関数を使い、整数があふれるときに 6 回だけ機械語で更新し、
  復帰後に古い値を含む全項の出力を照合した。定数や行幅が異なる場合のキャッシュの選択も調べた。
- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2`
  は 694、18、30、11 件が通った。構築子の引数の記述順、数値変換、コールバックの効果、
  1 項、64 項、65 項の正順と逆順を含む。
- 途中のテストで `say: ([p], 0, p)` に `Unsupported(FieldTail)` が出た。次の例は
  変更前の `5e2ab3dc03` でも `Prelude::standard().compile_cps_at` から同じ診断になる。
  構造体の各項を個別に表示して、比較する情報を残した。この表示の問題自体は未解決である。

```yu
struct pair {lo: int, hi: int}
my p = pair {lo: 1, hi: 2}
say: ([p], 0, p)
```

- `cargo test --offline --locked -p yu-core --features syntax,pdf --test cps_runtime -- --test-threads=2`
  で JIT 無効の 688 件が通った。JIT を含むデバッグ版 CLI で[再帰と展開の照合](../2026-12-18-resumptions/run.py)
  を `--jobs 2` で実行し、592 組が通った。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked -j2`
  が通った。組版の `Priced` と `letter` の既存の未使用警告があった。
  今回は Wasm 実行、ワークスペース全体のテスト、JIT 無効版の時間比較は行っていない。

## 追加の計測と照合結果

- [振替単独の最初の比較](series.csv)と同じ方法で[追加の 3 組](repeat.csv)を記録した。
  [日常例の追試](follow.py)は前回の[交互実行](../2026-12-31-call-windows/alternate.py)に
  振替、幅優先探索、文字列連結、ナップサックを渡した。新旧各 1 プロセスで、入力ごとに
  16 回予熱、16 回ずつ 16 組。[各組](follow.csv)の旧版と新版の時間の比の中央値を取り、
  その 16 個の中央値を比較した。計測に使った処理系は総計 32 プロセス、
  [計測コマンドの実時間の合計](meter.tsv)は 38.15 秒。各行は測定名、秒数、終了コード。
- 31 本と 13 本でそれぞれ新旧の結果が一致した。前者にはゼロ除算と範囲外アクセスの
  4 件の失敗が含まれる。更新の途中で出力する例は初回に 2,048 回を直接実行し、
  29 回を機械語で実行した後に戻り、2,078 回目で `2078` を一度出力して停止した。
  続く呼び出しでは 2,077 回を機械語で実行し、最終状態も一致した。
  [項を作る途中で継続を 2 回呼ぶ例](resume.yu)の出力は [旧版](resume-base.tsv)と
  [新版](resume-jit.tsv)のいずれも順に `1`、`2`、`2`、`107` だった。
- 直接実行関数の[旧版](code-base.txt)は 2,340 バイト、選んだ比較命令は 31 個。
  [新版](code-jit.txt)は 1,726 バイト、0 個だった。
- `lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が通り、
  `sorryAx` は検出されなかった。CI の実行例 24 本も通った。
  [RowCommits](../../../lean/Yulang/RowCommits.lean) の `staged` は `propext`、
  `Classical.choice`、`Quot.sound` を使用し、`offset` は公理なし、`named` は `propext` を使用した。
  検査済みの書き込み列と項位置に関する主張に限る。Rust の変換全体や生成した機械語の正しさは対象外である。
- `913fd02be2` の組版変更を含む先端に載せ直した後、再現手順から作った
  `crates/yu-core/src` と入力一式が測定時のものと同じことを再確認した。
  再現用スクリプトは計測に使った手順をまとめたもので、全工程を通した再計測は行っていない。
