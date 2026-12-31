# 測定と検査

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#添字代入と末尾追加を行うループの継続)

## 再現

Linux の Git 履歴付きチェックアウトで、未使用の出力先と論理 CPU 番号を指定する。
Rust、C コンパイラ、OCaml、Python 3、Node.js、Valgrind、GNU time、taskset を使用する。
[再現スクリプト](replay.sh)はソースを取り出してライブラリと計測器をビルドし、
作業用のディレクトリだけを最後に削除する。

```bash
bash notes/verification/2026-12-31-loop-memory/replay.sh /tmp/yuami-memory 6
bash notes/verification/2026-12-31-loop-memory/replay.sh /tmp/yuami-memory-first 6 first
```

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定。Rust 1.100.1、
Python 3.14.4、Node.js 26.14.0、OCaml 4.14.2。旧版は `c77b04fd82`、
中間版は `b3715e2643`、最終版は `75364c9a54`。全ての計測で旧版の
ソースを基に実行器とテストだけを差し替えた。旧版を `base` と表記し、
比較相手を `jit` と表記した。両方とも JIT を有効にして
`cargo build --release --offline --locked -p yu-core -j4 --features syntax,pdf,jit --lib`
でビルドした。時間比較の Yuami 実行器には mimalloc を使用した。
ディスクキャッシュは無効。他のビルドと並行したため、実行時間のばらつきが大きい。

## 計測範囲

- [入力](cases.py)は[日常例](../2026-12-31-call-windows/daily/bfs.yu)と
  [その変形](../2026-12-30-small-iterators/variants.py)から作る。
  厳密なレジスタ用のコンパイラが未使用の `use std::time::*` を受け付けないため、
  11 本の比較では両版でこれを除いた。日常例 16 本は元のファイルを使った。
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
- [他言語](peers.py)も 3 セッションで、順番を回し各 112 回実行する。
  予熱後の時間は Yuami と同じ方法で集計した。
  Python は list、[Node](peer.cjs) は Array、[Rust](../2026-12-30-small-iterators/maze.rs)
  は Vec を使う。初期化、キューの拡張、全訪問点の距離の合計を含む。
  他言語は関数から値が返るまでを測り、結果の文字列化と検算は計時外に置く。
- 中間版だけ、[4,096 組を扱う 12 例](../2026-12-31-branch-rows/compare.py)を
  旧版、OCaml List と初回条件で比較し、11 本の初回と予熱後をもう一度測った。
  [中間版の記録](first/meter.tsv)と[最終版の記録](meter.tsv)の合計で
  計時対象 75 プロセス（48 + 27）、45.25 秒。時間には制御用 Python の実行も含む。
- [命令数](counts.tsv)は Callgrind で[同じプログラムを 2 回実行](../2026-12-30-architecture-trials/count.rs)し、
  2 回目の `count::measured` とその呼び出し先を数えた。初回と予熱後の中間にあり、
  これらの入力ではまだ SSA の機械語を生成していない。時間比較とは別に調べた。

## 正しさの検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-loop-memory/Memory.lean)
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-loop-memory/Rows.lean)
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: --test-threads=2
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

[Memory.lean](Memory.lean) の 4 定理は配列の操作とリストの操作の一致、
書き込まないセルの保持、成功後の公開、後続の失敗時の巻き戻しを扱う。
[Rows.lean](Rows.lean) の 2 定理は行の復元と、入力を渡し直したときの反復を扱う。
公理の表示で現れたのは `propext` と `Quot.sound` の範囲。これらはセルの識別、
検査済みの添字、命令順、引数の形や非公開の作業領域を仮定した有限のモデルで、
Rust による変換や生成された機械語との対応は未証明。Lean 全体はビルドしていない。

[11 例の答え](answers.tsv)をスクリプト、通常実行、観測実行で照合した。
[実行深さ 12 通り](depth.tsv)では通常実行と観測実行の出力またはエラーを
132 組照合した。[旧版](steps-base.tsv)と[最終版](steps-jit.tsv)の反復数は
16 回の予熱後に時間比較とは別に記録した。機械語の欄は SSA に限る。

最終版で実行器と値のテスト 303 件、JIT 有効の `cps_runtime` 766 件と
ハンドラなどの 3 つのテスト群 11・18・30 件、JIT 無効の SSA テスト 95 件が
通った。計測したリリース用ライブラリにも `cps_runtime` を直接リンクし、
766 件が通った。整形、依存関係、ワークスペースの検査と Playground 用 Wasm の
コンパイル検査が通った。Wasm では既存の組版コードに未使用の警告が 2 件出た。
ブラウザ上の実行とワークスペース全体のテストは行っていない。
再現スクリプトは構文と入力の再生成、取り出すファイルの範囲を検査した。
実測は各手順を作業ディレクトリで実行したもので、再現スクリプトを新しい
ビルド先で最初から通す再測定は行っていない。
