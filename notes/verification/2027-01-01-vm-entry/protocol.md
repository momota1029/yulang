# 実行器の入口と作業領域の比較条件

[結果](README.md)・[計画](plan.md)・[共通の計時方法](../2026-12-31-first-vm/protocol.md)

## 比較の範囲

基準版は 896d4d335e。第 1 案は機械整数の範囲表現と SSA の空の機械語キャッシュの
処理を変更した。第 2 案ではこの上に、広い下限の補正後の表現選択と短い列の
固定幅の作業領域を加えた。第 3 案は使用する列数と行数に合わせて領域を決める。
第 4 案ではその初期化を一括し、多倍長整数の反復では端点を直接参照する。
計測時の差分は [replay.sh](replay.sh) を参照。
いずれも release の syntax,pdf が plain、syntax,pdf,jit が jit。
各 CSV 内の base と jit は比較の左と右を表す。plain の中では両方とも JIT 無効。
測定は WSL2 Linux x86-64、Core i7-12700、Rust 1.100.1、Python 3.14.4、
Valgrind 3.26.0。ほかのビルドと並行した。負荷が変わるため、別の組の絶対時間を
直接比べない。単発の数パーセントの差は判断材料にしない。

- 両版ともディスクキャッシュを無効にし、同じ mimalloc とメモリ上の出力先を使う。
  起動、ソース読み込み、コンパイル、スレッドの作成と終了、出力照合は計時外。
  ここでの「初回」はコンパイルしたばかりのプログラムに対する最初の実行を指す。
- [通常配置の計時](suites.sh)は CPU 6。各 3 セッション、両版の先行順を交替する。
  初回は各 7 組で、入力の切り替え直後の 1 組を除いた後に
  [先行順ごと](../2026-12-31-first-vm/balance.py)に 3 組の中央値を比較する。
  先行順 2 通りの幾何平均をセッションごとに取り、速度比の中央値と範囲を記録する。
  最初の組を含む値も残す。予熱後は 16 回予熱して 16 実行ずつ 6 組。
  入力別の速度比を幾何平均した。全入力を順に 1 回ずつ実行した総時間の比とは異なる。
- [短い処理](../2026-12-31-portable-dispatch/paths.py) 12 本と
  [配列と探索](../2026-12-31-ordered-stores/cases_multi.py) 26 本の初回は
  新しいスレッドを使う。main は短い 12 本に init と shared を加え、同じスレッド上で
  新しくコンパイルして初回を測る。forward と reverse は集合とビルドを測る順。
  confirm では CPU 10 で 12 本を追試する。機械語の生成と再利用を含む反復の
  回数は [従来の観測](../2026-12-31-portable-dispatch/after-jit.tsv) と照合する。
- [repeated](repeated.py) は下限を変えて 2,048 回ずつ範囲を作る。
  walk は 3 項の加算、fold は同じ加算を畳み込みで表す。map は 3 項の変換、
  exit は開いた範囲から 3 項で脱出する例。text は文字列からの切り出し、
  wide は全項が機械整数の上限を越える例。答えは Python で別に求めた。
- [追加比較](side.sh)では CPU 10 で第 1 案から第 2〜4 案それぞれへの変化を直接測る。
  repeated のほかに [sizes](sizes.py) で 1〜257 要素の畳み込みを 512 回ずつ実行する。
  同じフォルダの main だけは基準版とその案を比較する。
- [要求量](requests.sh) は JIT 無効の初回。システムアロケータを使い、出力用
  バッファを含めて Rust の要求件数とバイト数を数える。再確保は新しいサイズ全体を
  加算する。スタック、アロケータの管理領域、OS のマッピングは含めない。
  各行でプログラムは作り直す。同じプロセスを使うため、初期化は入力順にも依存する。

## 配置の対照

[初回の命令列](../2026-12-31-first-vm/trace.sh)から
[関数名を抽出](order.py)し、[同じライブラリを再リンク](layout.sh)する。
init と border の両方で実行した関数を先に、片方で実行した関数をその次に置く。
各集合内では基準のアドレス順を保つ。リンカーが破棄した重複シンボルには
並べ替えが適用されない。実際の結果は命令数とアドレスの分布で比較する。
製品ビルドには適用しない。実行した命令の先頭アドレスを含む 64 バイトと
4 KiB の区画数を数える。キャッシュミスやページフォルトを数えた値ではない。

[終了処理の登録](tls.py)は同じ命令記録に現れるスレッド固有のデストラクタ登録呼び出し。
集計対象は VM 内の実行区間に限る。共有配列の例で使う状態付き反復の表は、
コード生成前の実行回数も保持する。今回の空の SSA キャッシュとは別の表である。

## 再現

リポジトリのルートから履歴が取れる環境で実行する。出力先は新規のパスを使う。
ビルド先は終了時にスクリプトが削除する。比較に使える論理 CPU を 2 個指定する。

```sh
here=notes/verification/2027-01-01-vm-entry
bash "$here/replay.sh" /tmp/vm-entry 6 10
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$here/Range.lean")
```

最後に inputs を追加すると、ビルドや計時を行わず入力だけを出力する。

## Python と Node との比較

[sizes.py](sizes.py) の 11 本について、入力ごとに 512 個の範囲を処理する。
外側の位置 j は 1 から 512、内側の位置 i は j から j+n−1 とする。
各範囲を初期値 7 から始めて 2i+1 を加算し、その結果を合計する。
Python の整数で求めた閉じた式と照合する。値はすべて JavaScript の Number でも
正確に表現できる。Yuami は標準の fold を使い、[Python](peers.py) と
[Node](reference.mjs) は内側も for を使う。いずれも入力配列を作らない。

CPU 10 で 4 処理系の順を 4 実行ごとに回転させる。各 3 セッションで 16 回予熱し、
16 実行の中央値を 6 組取る。各セッションで 6 組の中央値を取り、3 セッションの
中央値と最小・最大を示す。Python はドライバ内で実行する。Node v26.14.0
（V8 14.6.202.34-node.58）と Yuami は独立したプロセスを使う。
Python と Node は計算関数の呼び出しだけを計時する。Yuami は VM を毎回作り、
メモリ上の出力への整数の表示も含める。結果のプロセス間通信は計時外。
起動費用や、同じ実装方式で純粋な加算だけを比較する実験ではない。

## 検証手順

最終版の対象テスト、依存関係とビルドの検査。依存キャッシュを使い、
ビルド先は専用のディレクトリを指定した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine:: cps::program::value:: --test-threads=3
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=3
cargo check --offline --locked -j4 --workspace
cargo test --offline --locked -j4 -p yu-core --features syntax,pdf --test cps_runtime -- --test-threads=3
cargo check --offline --locked -j4 -p yu-playground --target wasm32-unknown-unknown
```

[release 用のテスト](../2026-12-31-series-folds/release.sh) は計測した
JIT 有効ライブラリと同じ構文解析ライブラリを指定して実行する。
[境界入力](edges.py) は 8 種類の開始点に対して、空・逆順・上限を含む範囲、
上限を含まない範囲、下限を含む場合と除く場合の開いた範囲を検査する。
閉じた範囲で map、fold、列への展開、開いた範囲で表示と途中脱出の結果を調べる。

Wasm は wasm-bindgen 0.2.130 と Node で実行する。新規の出力先を指定する。
各入力でレジスタ実行、Playground の run と rerun の出力を照合する。

```sh
notes=notes/verification
here=$notes/2027-01-01-vm-entry
out=/tmp/vm-entry-wasm
bash "$notes/2026-12-31-dense-requests/wasm.sh" "$out"
bash "$notes/2026-12-31-short-entry/play.sh" "$out"
bash "$notes/2026-12-31-portable-dispatch/play.sh" "$out"
bash "$notes/2026-12-31-first-vm/play.sh" "$out"
bash "$notes/2027-01-01-portable-loop/play.sh" "$out"
bash "$here/play.sh" "$out"
bash "$here/edge-play.sh" "$out"
```

## 命令数と検証範囲

[列の命令数](columns.sh) は JIT 有効の初回について、計時と別に Callgrind の
収集区間を `Program::invoke` に絞った合計。ライブラリ内部も含む。
[アドレスの集計](../2026-12-31-first-vm/trace.py)の all_ir に対応し、
実行ファイル内だけを数える exe_ir より広い。負荷を測る時間には含めない。

[Lean の補題](Range.lean)は 6 件。差の上下限、有限範囲と開いた範囲の
要素位置、列が前の列と重ならないこと、使用するブロックと作業領域が
上限を越えないことを整数と自然数上で検査した。
[公理一覧](axioms.txt)の依存は propext、Classical.choice、Quot.sound の範囲内。
入力の型検査から Rust の実行までの対応、命令列への変換、メモリの実装は含まない。

`cargo test` での範囲の回帰は、スクリプト実行、レジスタ実行、単独コンパイル後の
実行、観測時の出力と期待値を照合する。OpenRange の下限補正と、全長が
64 ビットの usize に収まらない場合の末尾の取り出しも単体テストで調べた。
加算で多倍長へ移る場合などの部分的な確定については、
[テスト](../../../crates/yu-core/tests/cps_runtime/range_updates.rs) と
[設計上の範囲](../../design/2026-12-30-continuation-arguments.md#整数範囲と短い列の作業領域)を参照。

## 計時の集計

各フォルダの meter.tsv から 157 組を集計した。1 組はドライバ 1 個と子 6 個、
peers のみドライバ 1 個と子 9 個。子を含む計時プロセスは 1,108 個、
ドライバの実時間の合計は 387.65 秒で、全組の終了コードが 0 だった。
ビルド、出力照合だけの実行、命令と割り当ての調査は含めない。

| 対象 | 組数 | プロセス数 | 秒 |
| --- | ---: | ---: | ---: |
| 基準版の配置 | 4 | 28 | 6.63 |
| 第 1 案 | 30 | 210 | 105.02 |
| 第 2 案と補足比較 | 41 | 290 | 105.55 |
| 第 3 案と補足比較 | 41 | 290 | 86.78 |
| 第 4 案 | 30 | 210 | 56.60 |
| 第 4 案の長さ別比較と追試 | 7 | 52 | 21.00 |
| 第 4 案の配置 | 4 | 28 | 6.07 |

補足で 3 要素と 256 要素の Callgrind の記録を callgrind_annotate で分解した。
memset_ir は関数名が __memset_ で始まる行の自己費用の合計で、この環境では
libc の __memset_avx2_unaligned_erms が該当した。呼び出し元は限定していない。
