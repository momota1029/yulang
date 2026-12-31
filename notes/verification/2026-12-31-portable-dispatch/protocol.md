# 整数比較と分岐の測定条件

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#比較から次の継続までの命令をまとめる)

## 再現

Git の履歴を含むリポジトリのルートから、新しい出力先と使用可能な論理 CPU を指定する。
Linux x86-64、Rust、C コンパイラ、GNU time と binutils、taskset、Python 3、
Valgrind の Callgrind を使う。Wasm と Lean は別に検査する。

```bash
here=notes/verification/2026-12-31-portable-dispatch
bash "$here/replay.sh" /tmp/yuami-dispatch 6 final 10
bash notes/verification/2026-12-31-dense-requests/wasm.sh /tmp/yuami-play
bash notes/verification/2026-12-31-short-entry/play.sh /tmp/yuami-play
bash "$here/play.sh" /tmp/yuami-play
cd lean
lake env lean --trust=0 -DwarningAsError=true "../$here/Dispatch.lean"
```

[再現スクリプト](replay.sh)は 5594b33221 を基準に実行器に関わるファイルだけを重ねて、
JIT 有効と無効の release を作る。今回は専用のビルド先の既存の成果物も再利用し、
各工程を個別に実行した。スクリプトの構文と生成する入力を照合した。空の出力先から
一括スクリプトを最後まで再実行してはいない。
第 3 引数の省略時は最終版 184cbc5b01 を用いる。出力先を変え、第 3 引数に initial を指定すると
中間版 d55f548882 を再現する。計測中に組版の更新が入ったため、測定用の変更は
5594b33221 に重ね、統合用の変更は aed087ae1d から載せ直した。
中間版で測った f682b3496b と d55f548882 の実行器は同一。
Git の先端に載せ直した後で対象のテストと Wasm の照合を行った。

WSL2、Core i7-12700 の論理 CPU 6、Rust 1.100.1、Python 3.14.4、Valgrind 3.26.0。
表の base と jit は旧版と変更版を表す。ディレクトリ jit は syntax,pdf,jit、
plain は syntax,pdf で、同一ディレクトリ内の両版で同じ機能を有効にした。
実行器には mimalloc をリンクした。ディスクキャッシュは無効。ほかのビルドや
組版処理と並行しており、異なる組で測った時間同士は直接比較しない。

## 時間と入力

[前回の条件](../2026-12-31-short-entry/protocol.md)を引き継ぐ。
一回は新しい VM の生成から結果を出力バッファに書き込むまで。実行中の機械語生成を
含み、プロセス起動、解析、レジスタ命令へのコンパイル、スレッドの作成と終了は除く。
出力は全件期待値と照合した。[計時](measure.sh)の速度比は 1 より大きければ短縮。

- paths は[対象の 12 本](paths.py)。offset は 83 × 83 の格子を 16 反復で抜ける探索、
  resume は 17 反復で 5 回要求、changing は停止位置を変えて 128 回呼ぶ。
  inner は 131 反復の内側で末尾再帰と 260 回の要求、queue100 と stop は
  キューを更新し 100 回の再開と 10 回目の打ち切りをそれぞれ試す。
  inside、border、mixed、either は 9 × 8 の座標で枝を選んで要求する。
  variable91 は 91 反復で 4 組ずつ読み、pair は 131 組を専用経路で畳み込む。
- warm は[配列と探索 26 本](../2026-12-31-ordered-stores/cases_multi.py)、
  branches は[再開と頻度 8 本](../2026-12-31-resumed-loops/branches.py)、
  dense は[連続した要求 10 本](../2026-12-31-dense-requests/dense.py)、
  daily は[日常例 16 本](../2026-12-31-recursive-code/measure.py)。
- これらの時間は ms。各セッションで同じプログラムを 16 回予熱後、
  16 回ずつ 6 組。4 回ごとに版を交代し、組、セッションの順に中央値を取る。
  3 セッションの中央値同士の比を使う。
- first は paths、cold は warm の各入力を毎回新しいプログラムとスレッドで
  実行する。単位は µs。各版交互に 7 回の中央値を割り、3 セッションの
  比の中央値を取る。いずれの表の min と max もセッションごとの比の両端。

[順序を変える比較](compare.sh)では各ビルドの 7 組を順方向と逆方向で測った。
初回、配列の共有と再開にばらつきがあったため、paths、first、warm、cold、dense を
改めて調べた。表の forward、reverse、third は各比較を表し、
[集計](report.py)の geomean は各表の速度比の幾何平均である。
入力に重複があるため、異なる組の平均をさらに一つにまとめることはしていない。

## 命令の計数

[調査用の実行](inspect.sh)では 17 回目の Callgrind の Ir を記録する。
[集計](read.py)の run と portable は Program::run_with_args と
ssa::portable::run の呼び出し先を含む命令数で、後者は前者の一部である。
dispatch は命令種別を読み出す間接ジャンプの実行回数。コンパイラが同じ
振り分け部分を複製するため、逆アセンブル結果から該当箇所を全て選ぶ。
今回のバイナリでは旧版 1 か所、変更版 2 か所。浮動小数点演算と列の表現を
選ぶ別のジャンプを除いた。バイナリの形に依存するので、別のビルドでは
命令の先頭からオフセット 2 の判別子を読む位置を再確認する。
旧版の 12 本の回数は調査用ビルドで命令ごとに記録した行数とも一致した。
調査用の時間は速度比較に使っていない。
begin は同じ実行器の初回を切り出した命令数で、prepare は portable::prepare
の呼び出し先を含む命令数。コンパイラのインライン化の影響を受ける。

[前回と同じ 2 本の順序](../2026-12-31-dense-requests/short.sh)でも別に
調べた。入力順でアロケータなどの命令数に差が出るので、この小さい組の
small と 12 本の dispatch の数値は別に示す。

## 検算

[112 回目の検査に使う実行器](../2026-12-31-loop-handoff/steps.rs)は通常実行の
予熱回数を 111 に変更して使った。観測実行と通常実行の出力を照合し、通常実行は
evaluate_ssa の報告を読んだ。対象 12 本で旧版・変更版、JIT 有効・無効の 4 通りの
計数が一致した。いずれも SSA の機械語実行は 0 である。
[比較の組み合わせ](guards.py)は、3 種類の比較を 2 か所、論理積と論理和を
2 か所、初期値を 0 と機械整数上限付近に変えた 72 件。
[計算結果](guards.tsv)を Python で求めた期待値、Script、通常実行、観測実行で照合した。
[12 本の答え](path-answers.tsv)も 3 経路で一致した。
[前回の検算](../2026-12-31-short-entry/protocol.md)から窓 44、版 84、接頭部 132、
再開 360、読み取り 36、深さ 311 件を引き継ぎ、既存の出力と照合した。

```bash
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- machine::ssa::portable machine::ssa::memory --test-threads=2
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --test cps_runtime -- ssa::branches ssa::memory ssa::inner ssa::plans ssa::dense --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- machine::ssa::portable::fuse --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine:: cps::program::value:: --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j3 -p yu-core --features syntax,pdf --test cps_runtime -- ssa:: local_loops:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j3
cargo check --offline --locked -j3 -p yu-playground --target wasm32-unknown-unknown
```

ライブラリの対象 321 件、cps_runtime 808 件と関連する 11、18、30 件、
JIT 無効の対象 184 件が通った。release のライブラリでも cps_runtime 808 件が通った。
書式、依存関係、ワークスペースと Wasm の check に成功。全パッケージの
全テストは実行していない。

[Lean の補題](Dispatch.lean)は conjunction、disjunction、compareBranch の
3 件とも依存公理なし。枝の結果が指定の引数を介してだけ観測されるという仮定で
評価の規則を調べた。Rust の検出処理、ラベルや飛び先の正当性は証明の範囲外である。

Node 26.14.0 と wasm-bindgen 0.2.130 で release の WebAssembly を検査した。
既存の 54 本と 31 本に[今回の 12 本](play.sh)を加え、ソースが一致する 3 本を除くと
94 本。[今回の出力](paths-play.tsv)を含め、期待値と evaluate_ssa の初回、再実行、
Playground の run、rerun を照合した。ブラウザの UI と Wasm の速度は測っていない。

## 計時の合計

[中間版](initial/summary.tsv)は 38 組、266 プロセス、96.59 秒。
[最終版](summary.tsv)は同じ 38 組と論理 CPU 10 の初回の追試 4 組を合わせて
42 組、294 プロセス、79.83 秒。計時ドライバと各 3 セッションの実行器 2 個で
1 組 7 プロセス、合計 560 プロセス、計時 176.42 秒。ビルド、検算、集計、
Callgrind と確保の調査は別に行った。CSV から全 80 組の表を再生成し照合した。
別の CPU での 4 組は summary 表に含めない。再現スクリプトの第 4 引数にその
CPU を指定すると、最終版についてこの追試も実行する。
