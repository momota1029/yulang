# 計測と再現

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#分岐と除算を含む累積値を行順に更新する)

## 再現

Linux の履歴を含むチェックアウトで、未使用の出力先と CPU 番号を指定する。
Rust、OCaml、Python 3、Valgrind、GNU time、C コンパイラ、ripgrep を使用する。
[再現用スクリプト](replay.sh)は両版のソースを取り出し、それぞれのライブラリに
計測器をリンクする。作業用のソースとビルドは最後に削除する。

```bash
bash notes/verification/2026-12-31-scalar-steps/replay.sh /tmp/yuami-steps 6
bash notes/verification/2026-12-31-scalar-steps/replay.sh /tmp/yuami-first-steps 6 first
```

WSL2 Linux x86-64、Core i7-12700、論理 CPU 6 固定。Rust 1.100.1、
OCaml 4.14.2、Python 3.14.4。旧版 `ba6166f1d9` が `base`、`jit` は
通常の再現では最終版 `e4b032294d`、引数 `first` を付けた場合は中間版 `679b82c0e5`。
測定中に組版の変更 `5fbbb55372` が入ったため、上の 2 つは載せ直した後の
コミットを指す。比較はどちらも旧版を基に、本変更の SSA とテストだけを
取り込んだソースで行った。再現用スクリプトも同じ構成を使う。
すべて JIT 有効で `cargo build --release --offline --locked -p yu-core
-j4 --features syntax,pdf,jit --lib`、時間比較には mimalloc を使った。
実測では旧版に[前回](../2026-12-31-series-folds/protocol.md)の最終ライブラリを
再利用し、`crates/` に差がないことを照合した。他のビルドと並行した。

- [初回](../2026-12-31-branch-rows/compare.py)は両版と OCaml List で
  [4,096 組の同じ 12 例](../2026-12-31-pair-traversals/prepare.py)を交互に測った。
  各回、列の生成から出力文字列の作成までを含め、起動、コンパイルは除いた。
  Yuami は新しいスレッドとプログラムを使い、計時に VM 作成と解放を含めた。
  機械語の生成・再利用・実行が初回にはないことを別の実行で検査した。
  OCaml の実行直前の GC は計時外。予熱なしで 7 回ずつ 3 セッション、
  改めて同じ比較を 1 回行った。
- [条件を変えた例](control.py)は 2 版を交互に実行して同じ回数測った。
  2 例は元の入力と同じ。追加の 8 例では負の剰余と商を含む組を使い、
  符号付きの整数演算で各行の正解を Python で計算した。
- [予熱後](../2026-12-31-pair-traversals/compare.py)と
  [日常例](../2026-12-31-recursive-code/measure.py)では 16 回予熱し、
  16 回ずつ 6 組を 3 セッション。予熱後の OCaml では出力の文字列化を計時しない。
  [反復数](steps.tsv)の検査は計時と別に行った。
- 各測定で出力を照合する。初回はセッションごとに 7 回の中央値を取る。
  予熱後は 16 回の中央値を 6 組分取り、その中央値を使う。速度比は同一セッションの
  中央値同士の比、12 本全体の速度比は各セッションで各例の比の幾何平均を取る。
  3 セッションにわたる中央値と範囲を報告する。
- [命令数](counts.tsv)は Callgrind で計時とは別に調べた。
  [同じプログラムを 2 回実行](../2026-12-30-architecture-trials/count.rs)し、
  両方の正解を照合した。`second_run` は 2 回目の VM 実行全体、
  `portable_both_runs` は 2 回分の `portable::run` の合計。
  [いずれも呼び出し先を含む](counts.py)。
- [ページフォールトの検査](faults.py)は旧版と中間版の初回用バイナリだけに
  [計数用の共有ライブラリ](minor.c)を読み込む。CPU 時間の読み出しを
  `getrusage(RUSAGE_THREAD)` の `ru_minflt` に置換し、各 7 回の差分を記録した。
  この別実行の時間は速度の比較に使わない。
- [ヒープの要求](../2026-12-31-node-storage/alloc.rs)は予熱と観測実行を省き、
  計算済みの正解を読み込んで中間版と最終版で各 1 回測った。計時とは別の
  システムアロケータを使い、再確保は変更後の全バイト数を要求量に含める。
  アロケータ内部の領域、スタックとマッピングを含まない。
  [中間版](first/requests.tsv)・[最終版](requests.tsv)

## 検査

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-scalar-steps/Transfer.lean)
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-series-folds/Moments.lean)
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- 'machine::ssa::portable::block::' 'program::value::packed::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
```

[Transfer.lean](Transfer.lean) の `Finish.bound` と `growth` は `propext` と
`Quot.sound` を使い、`Finish.exact`、`intermediate`、`fold` はこれに加えて
`Classical.choice` を使う。選ばれた更新、その上界、各行での対応を仮定する。
計画の認識や Rust の実装全体はこの検証に含めない。

[前回の 5 定理](../2026-12-31-series-folds/Moments.lean) も再検査した。
一次式の集計では商に関する係数が 0 の項を落とす。互除法による和の計算は
実装の検査に含めた。小さい入力 26,208 通りと大きい値を含む 7 通りで
6 項の総和を逐次計算した値に、各 4 組の係数を掛けたものと照合した。

[出力の比較](../2026-12-30-indexed-sums/check.rs)では Script、通常のレジスタ実行、
観測付き実行の 3 経路を使った。既存の 62 本に加えて
[式 12 種と列 3 種の組み合わせ](matrix.py)で、各例の初期値と引数を
3 回変えた。[36 本の出力](matrix.tsv)は中間版と最終版で同じだった。
[深さ別の検査](../2026-12-30-everyday-integration/depth.rs)の
[528 通り](depth.tsv)も[前の結果](../2026-12-31-branch-rows/depth.tsv)と照合した。
[release の実行テスト](../2026-12-31-series-folds/release.sh)には計測したライブラリを
直接リンクする。実測ではビルド先を共用したため、対応する構文解析器のライブラリを
`YU_SYNTAX_RLIB` で指定した。再現時は一時ビルドの 1 個を使う。

両版で対象の単体 16 件、組の実行テスト 41 件、直接リンクした release 版の
実行テスト 752 件が通った。最終版では範囲を広げた単体 303 件、実行テスト 752 件、
関連 11、18、30 件、JIT 無効で組の実行テスト 34 件も通った。
書式・依存グラフ・ワークスペースと Playground の Wasm 向け検査が通った。
組版の `Priced` と `letter` の未使用警告 2 件は残る。
組版の変更を含む先端に載せ直した後で、書式・依存グラフ・ワークスペースと
JIT 有効の実行テスト 752 件を再検査した。計時は組版変更前のソースに限る。
Wasm 上の実行、全機能のテスト、Lean プロジェクト全体の検証は行っていない。

## 計測枠

[中間版](first/meter.tsv)と[最終版](meter.tsv)の各比較は、初回と追試が各 9、
予熱後が 9、日常例が 6、条件を変えた例が 6 プロセス。中間版のページフォールト
検査の 2 プロセスを含め、計時したのは計 80 プロセス、比較器の実時間は
10.34 秒と 5.75 秒で計 16.09 秒。ビルド、正解の照合、時間を比較しない
Callgrind 18 プロセスと確保要求の計数 2 プロセスは別に扱った。
実測では旧版の命令数を両比較で共用した。
