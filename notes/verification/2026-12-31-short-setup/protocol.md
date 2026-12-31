# 測定と検査

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#短い反復の準備)

## 再現

Linux の Git 履歴付きチェックアウトで、未使用の出力先と論理 CPU 番号を指定する。
Rust、C コンパイラ、OCaml、Python 3、Valgrind、GNU time、taskset を使用する。
[再現スクリプト](replay.sh)はソースを取り出してライブラリと計測器をビルドし、
作業用のディレクトリだけを最後に削除する。

```bash
bash notes/verification/2026-12-31-short-setup/replay.sh /tmp/yuami-short 6
```

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定。Rust 1.100.1、
Python 3.14.4、OCaml 4.14.2。旧版は `dd87376385`、計画の準備を変えた
中間版は `2a935680bd`、配列の複製も変えた版は `aa21070923`、
初期化と追加の確保を変えた最終版は `8fe095e6c8`。
全て旧版のソースに実行器とテストの変更だけを載せた。
[中間版の比較](phase/cold.txt)は旧版と中間版、
[複製変更の比較](change/cold.txt)は中間版と複製変更版、
[複製変更まで](overlay/cold.txt)は旧版と複製変更版、
[初期化と追加](fill/cold.txt)は複製変更版と最終版、それ以外は旧版と最終版。
各組の前者が `base` または `old`、後者が `jit` または `new`。
全ての版に JIT を含む。`cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib`
を使い、旧版のみ `-j4` で既存のビルドが最新であることを検査して使用した。
時間比較の Yuami は mimalloc を使用し、ディスクキャッシュを無効にした。
他のビルドと並行したので、異なる回の絶対時間を直接比較しない。

## 計測範囲

- [前回の 11 本](../2026-12-31-loop-memory/cases.py)に
  [7 本](inputs.py)を加えた。6,889 語の初期化、途中終了までの更新
  1・16・17・256 回、別名を持つ配列、書き込み 5 回と読み取り 512 回を比べる。
  日常例の 16 本では未使用の `use std::time::*` も残している。
  [実行手順](measure.sh)は起動、読み込み、フロントエンドのコンパイルを除き、
  VM の作成から答えの文字列をバッファに書くまでを含む。出力は毎回照合する。
- [初回](../2026-12-31-first-traversal/cold.py)は各回に新しいプログラムと
  スレッドを用意し、旧版と比較相手の実行順を交互にして各 7 回、3 セッション。
  セッションごとの中央値を取り、同一セッション内の速度比の中央値と範囲を報告する。
  各版の所要時間の中央値同士の比と異なる場合がある。別の初回に、
  SSA の機械語の生成・再利用・実行がいずれもないことを検査する。
- [予熱後と日常例](../2026-12-31-recursive-code/measure.py)は同じプログラムを
  再利用し、4 回ずつ実行順を入れ替える。16 回予熱後、各 16 回の中央値を
  6 組取り、その中央値を 1 セッションの値とする。時間は 3 セッションの中央値で、
  速度比は両版の時間の比、範囲は各セッション内の比の最小と最大を示す。
  `first_*_ms` は予熱 1 回目で、同じスレッドの機械語を利用する可能性がある。
  `total_speedup` は予熱と JIT 生成を含む 112 回の合計時間の中央値同士の比。
- [4,096 組を扱う 12 例](../2026-12-31-branch-rows/compare.py)も
  初回条件で OCaml List と比較した。3 処理系の順番を入れ替え、各 7 回を
  3 セッション行った。OCaml はネイティブコンパイル済みの関数を使う。
- [中間版](phase/meter.tsv)・[複製変更](change/meter.tsv)・[複製変更まで](overlay/meter.tsv)・
  [初期化と追加](fill/meter.tsv)・[最終版](meter.tsv)
  の合計で計時対象 120 プロセス、67.24 秒。時間には制御用 Python も含む。
- [命令数](profile.sh)は Callgrind で[計測器](../2026-12-30-architecture-trials/count.rs)
  の予熱を外し、初回の `count::measured` とその呼び出し先を数えた。
  `plan`、`bind`、`portable` はそれぞれ `ssa_plan`、`Array::bind`、
  `portable::run` の呼び出し先を含む。繰り返し転送命令も展開して数えるため、
  バイト数の削減からそのまま時間の削減率は求められない。
- [確保の検査](../2026-12-31-node-storage/alloc.rs)も予熱を外した。
  初回実行の Rust のヒープ確保を System アロケータに転送して数える。
  `requests` は再確保も含み、`bytes` は各要求の新しい大きさの合計。
  `peak` は実行開始時からの生存バイト数の差の最大値で、スタックと
  アロケータの管理領域を含まない。命令数と確保の検査は計時から分離した。

## 正しさの検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-short-setup/Overlay.lean)
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: --test-threads=2
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

[Overlay.lean](Overlay.lean) の 4 定理は有効な添字での読み出し、途中での一括反映、
記録の適用順、定数列に二段階の変更を加えた結果と `Vector.replicate` から
順に更新した結果との一致を扱う。公理の表示で現れたのは `propext` と
`Quot.sound`。配列の識別と形、添字の検査、書き込み順の保存を仮定したモデルで、
Rust 実装の正しさや機械語との対応は未証明。Lean 全体はビルドしていない。

[18 本の答え](answers.tsv)をスクリプト、レジスタでの通常実行、観測実行で照合した。
[実行深さ 12 通り](depth.tsv)についても、通常実行と観測実行で出力またはエラーが
216 組一致した。[旧版](steps-base.tsv)と[最終版](steps-jit.tsv)の 16 回予熱後の
SSA の反復数、機械語での反復数、送信、打ち切り、巻き戻しの回数は全例で一致した。
機械語の欄は SSA に限る。別名を残す `shared` と初期化だけの `init`、
ナップサックの `knapsack` では SSA の反復数は両版とも 0 だった。

[追加の 44 例](windows.py)では、列の長さを 1,023、1,024、1,025、8,192 に変え、
更新回数 0～65 の 11 通りで同じ位置の再更新、キュー、元の列、先頭と末尾を
除いたビュー、次の書き込み後の列を照合した。上の 3 経路と Python で独立に
計算した期待値が[全例](windows.tsv)で一致した。

最終版で実行器と値のテスト 310 件、JIT 有効の `cps_runtime` 769 件と
`script_handler_state`、`script_resumed_hygiene`、`script_bind` の合計 59 件、
JIT 無効の SSA テスト 98 件が通った。計測に使ったリリース用ライブラリにも
`cps_runtime` を直接リンクし、769 件が通った。整形、依存関係、ワークスペース、
Playground 用 Wasm のコンパイル検査が通った。既存の組版コードの未使用警告が
2 件あった。ブラウザ上での実行とワークスペース全体のテストは行っていない。

再現手順は各シェルスクリプトの構文、生成した入力、取り出すファイルの範囲、
19 組の生値からの再集計を検査した。実測は各段階で上の手順を実行したもので、
再現スクリプトを新しいビルド先で最初から通す再測定は行っていない。
