# 反復の準備を測る条件

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#成功した範囲反復の再入場)

## 再現

履歴のあるチェックアウトのルートで新しい出力先と論理 CPU を指定する。
Linux、Rust と C のコンパイラ、Python 3、GNU time、taskset、Valgrind と
callgrind_annotate を使う。Wasm と Lean の検査は独立している。

```bash
bash notes/verification/2026-12-31-short-entry/replay.sh /tmp/yuami-short-entry 6
bash notes/verification/2026-12-31-dense-requests/wasm.sh /tmp/yuami-entry-play
bash notes/verification/2026-12-31-short-entry/play.sh /tmp/yuami-entry-play
cd lean
lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-short-entry/Entry.lean
```

[再現スクリプト](replay.sh)は基準 4fc75955af に対象ファイルを重ねて、
中間版 8b4f8d72b1、変更版 7e73239068 の順に実行する。一時ディレクトリは
終了時に削除し、表とログを残す。今回の測定では既存のビルド先を再利用して
各工程を個別に実行した。まとめたスクリプトの構文、入力と重ねるファイルの
内容を確認した。空のビルド先からの通し実行は行っていない。

環境は WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6、Rust 1.100.1、
Python 3.14.4、Valgrind 3.26.0。表の base と jit はいずれも JIT 有効。
ディスクキャッシュは無効。計時用の実行器には mimalloc をリンクした。
別のビルドも並行しており、別の組で測った時間同士は直接比較しない。

```bash
cargo build --release --offline --locked -p yu-core -j5 --features syntax,pdf,jit --lib
```

## 何を測ったか

[時間](measure.sh)は[前回の条件](../2026-12-31-dense-requests/protocol.md)を引き継ぐ。
1 回は VM の作成から結果の文字列化と出力バッファへの書き込みまで。
実行中の機械語生成を含む。起動、ソースの解析とレジスタ命令へのコンパイル、
スレッドの作成と終了を除く。各出力を照合した。

- [初回](../2026-12-31-first-traversal/cold.py)は毎回新しいプログラムと
  スレッドを使う。旧版と対象版を交互に各 7 回、3 セッション。
  速度比は各セッションの中央値同士を割った後、その 3 個の中央値を取る。
- [予熱後](../2026-12-31-recursive-code/measure.py)は同じプログラムを使い、
  VM は毎回作り直す。16 回予熱し、16 回ずつ 6 組、3 セッション。
  4 回ごとに実行器を切り替える。組、セッションの順に中央値を取り、
  3 セッションの中央値同士の比を使う。total は予熱を含む。
  初回と予熱後の min、max は各セッションでの比の最小と最大。
- [配列と探索の 26 本](../2026-12-31-ordered-stores/cases_multi.py)は
  初回 cold と予熱後 warm。[送信頻度 8 本](../2026-12-31-resumed-loops/branches.py)
  は初回 fresh と予熱後 branches。[要求の 10 本](../2026-12-31-dense-requests/dense.py)
  は初回 first と予熱後 dense。ほかに予熱後の送信 5 本と日常例 16 本を測った。
- [再入場の 5 本](reentry.py)も予熱後の測定。one は 8 回の配列更新と
  更新前の値の読み出し。again は同じ関数を 256 回、four は 4 か所を
  64 周、twelve は 12 か所を 22 周して同じ VM 内で呼び出す。
  changing は 128 回、4 要素の列の先頭と終了位置を変えて読み取る。
  入力の表現が同じ場合に値と長さの変更が失われないかも調べた。

[中間版](initial/meter.tsv)と[追試](initial/second/meter.tsv)、
[変更版](meter.tsv)と[追試](second/meter.tsv)でそれぞれ 9 組。
追試では組の順序を反転した。初回と同じ VM での繰り返しにばらつきがあり、
Wasm のビルド終了後に初回、予熱後、再入場、日常例の [4 組](recheck/meter.tsv)
を再測定した。1 組は計時ドライバ 1 個と実行器 2 個 × 3 セッション。
計 40 組、280 プロセス、計時合計 77.30 秒。40 個の CSV から集計を再生成し照合した。
ビルド、検算、集計、確保と命令の調査は計時に含めない。

## 時間と独立の照合

[初回の命令数](inspect.sh)は count::measured、
[予熱後の命令数](../2026-12-31-dense-requests/short.sh)は 17 回目の
Program::run_with_args を Callgrind で調べた。各列は呼び出し先を含み、
インライン化の影響を受ける。列の合計は総数にならない。調査時の経過時間は使わない。

[確保要求](../2026-12-31-node-storage/alloc.rs)は実行単位で System への
要求を数える。requests は初回、hot は 16 回実行後の値。requests 列には
再確保も含む。bytes は再確保時の全サイズを足した累計、peak は生存量の最大増分。
スタックやアロケータの管理領域、生成した機械語のページは除く。
[反復の計数](../2026-12-31-loop-handoff/steps.rs)の trace_local は
観測実行の局所反復数、steps と native は別の通常実行での SSA の反復数と
そのうち機械語になった数。観測実行では今回の選択を使わない。

## 検査コマンド

```bash
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- machine::lanes::stateful::entry machine::ssa::memory machine::lanes::cycles::range program::image:: --test-threads=2
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --test cps_runtime -- local_loops::entry ssa::dense ssa::plans --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

[Lean の補題](Entry.lean)は rebind、prefer ともに依存公理なし。
変換がコードと入力の表現にだけ依存すること、各評価が成功時に同じ結果を返すことを
仮定した規則である。Rust の変換器の正当性全体を示すものではない。

対象のライブラリ 316 件、cps_runtime 808 件、ハンドラと束縛の 11、18、30 件、
JIT 無効の対象 184 件が通った。release のライブラリで cps_runtime 808 件も通った。
書式、依存関係、ワークスペースと Wasm の check に成功。全パッケージの
全テストは実行していない。

[窓 44 件](../2026-12-31-short-setup/windows.tsv)、
[版 84 件](../2026-12-31-loop-handoff/versions.tsv)、
[接頭部 132 件](../2026-12-31-ordered-stores/prefixes.tsv)、
[再開 360 件](../2026-12-31-resumed-loops/shots.tsv)、
[読み取り 36 件](../2026-12-31-dense-requests/reads.tsv)、
[深さ 311 件](../2026-12-31-ordered-stores/depth.tsv)と既存入力の出力を再照合した。
[再入場の 5 件](reentry-answers.tsv)も Script、通常、観測の結果が一致した。
steps、sites、resumed、dense の各 TSV は base と jit で同一。

Node 26.14.0 と wasm-bindgen 0.2.130 で release の WebAssembly を実行した。
[前回の 54 件](../2026-12-31-dense-requests/wasm.sh)と
[今回の 31 件](play.sh)について、evaluate_ssa の初回と再実行の答え、
SSA の反復数の一致と機械語への変換がないことを検査した。
Playground の run、rerun も期待値と一致した。[追加分の出力](entry-play.tsv)。
ブラウザ上の UI と Wasm での速度は調べていない。
