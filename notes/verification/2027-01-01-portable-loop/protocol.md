# 伸びる配列の計測と検算

[結果](README.md)・[計画](plan.md)・[基準版での初回測定](../2026-12-31-first-vm/protocol.md)

## 何を比較したか

WSL2 Linux x86-64、Core i7-12700、Rust 1.100.1、Python 3.14.4、
Valgrind 3.26.0。release の syntax,pdf が plain、syntax,pdf,jit が jit。
同じ mimalloc、キャッシュ無効、出力先はメモリ上のバイト列。
タイムスタンプの前後に処理系の起動、入力の読み込み、コンパイル、スレッドの作成と
終了、出力の検算を含めない。ほかのビルドと並行しており、負荷は一定でない。
異なる組の絶対時間同士や、複数の測定の速度比を掛け合わせて評価しない。

基準版は 6d8a6e73cd。その上に実行器と回帰テストの差分だけを適用した。
最初の案は [initial](initial/results.tsv) に一式を保存した。
[第 2 案](isolated/results.tsv)は末尾追加の準備を別の関数に置き、途中終了し得る計画を
先に除外する。第 3 案は追加の判定を通常の解釈ループから分離し、専用の計算領域に
引数を直接設定する。第 4 案ではこれにレジスタの初期容量を加えた。
計時の途中で入った組版の変更は 4 案とも計時対象外。比較表と CSV の base と jit は
それぞれ対の左と右であり、plain 内の jit も JIT 無効である。

- [11 本](streams.py)は毎回 2,048 回の反復で、期待値を Python で別計算した。
  queue と reply は従来の入力と同じ。動的な添字、開始位置、隣り合う読み取り、
  追加前後の長さ、古い列の参照、応答が次の追加値を決める例を含む。
  append は読み出さない。conditional だけは条件付きで追加する。
- [対比較](pairs.sh)では [計時ドライバ](../2026-12-31-recursive-code/measure.py)に
  同じ入力を両版で渡して毎回の答えと使用した実行器を検査する。3 セッションで
  それぞれ両版を起動し直す。中央のセッションだけ入力を逆順にする。
  各版を 4 回ずつ交互に実行し、16 回の予熱後に 16 回ずつ 6 組を測る。
  各組の中央値の中央値を各セッションの値とし、3 セッションの中央値同士を割る。
  min_speedup、max_speedup は対ごとの速度比の最小と最大。最初の 1 回は
  first_old_ms、first_new_ms に残す。単位は CSV が ns、個別の表が ms。
- [集計](results.py)の geomean10 は条件付きの対照を除く 10 本の速度比の幾何平均。
  cpu_geomean10 は同じ入力の CPU 時間の速度比。min10 と max10 は入力間の範囲。
  [controls](controls/plain.txt) は論理 CPU 6、[second](second/plain.txt) は CPU 10。
  [追加対照](past.sh) は基準版の CPS program とその配下にだけ 1f74072ae9 を適用した。
  past-base は追加対照と基準版、past-new は追加対照と変更版。
- 前回と同じ [22 組](../2026-12-31-first-vm/compare.sh)も CPU 6 で実施した。
  初回の first は短い 12 本、cold は配列と探索 26 本。各 7 組中、切り替え時の
  1 組を除き、[先行順ごとに中央値を取ってから平均](../2026-12-31-first-vm/balance.py)
  した値を balanced とした。時間は µs。main は 14 本をメインスレッドで測る。
  paths と warm はそれぞれ同じ 12 本と 26 本の予熱後、daily は日常例 16 本。
  forward と reverse で集合とビルドの順を入れ替えた。短い 12 本は
  [CPU 10 でも追試](confirm.sh)した。共通の入力があり、集合間の平均は取らない。

## 配置と命令の検査

[配置の変更](slide.sh)は JIT 無効の同じライブラリとドライバを rust-lld で
リンクするときだけ行う。読み取り専用データの前に 64、192、576、1,024 バイトを
置いた。実際の .text 先頭の移動量は 64 の場合から 0、128、512、896 バイトだった。
予備の 128 は 64 とアドレスが同じだったため計時前に外した。
[機械語の照合](inspect.py)では、各版内で移植用の実行器、通常の VM ループ、
VM 入口、変更版では追加専用の本体のバイト列が 4 配置で一致し、すべて同じだけ
移動したことを検査した。[全体の比較](delta.py)では別ライブラリの 2 関数で
計 6〜12 バイトが異なる。データの位置も動く。版間で同じアドレスを保証する試験や、
64 バイト行内の開始位置を変える試験はしていない。

[layout](layout/versions-64.txt) 内の base-N、new-N は各版で 64 と N を比較し、
versions-N は同じ指定 N で両版を比較する。標準のリンク結果とは別に扱う。
[Callgrind](count.sh) は同じ標準ドライバの 1 回の実行を検算し、Program の
invoke 内の命令数を集計する。追加対照は run_with_args の範囲なので、入口の
転送処理も含み得る。append 列は Append::run が記録にあるかを示す。
別に [初回の 8 入力](../2026-12-31-first-vm/trace.sh) で通過した命令を調べた。
[frames](frames.py) の stack_sub は入口でスタックポインタから引くバイト数。
スタック使用量の最大値やキャッシュミス回数を測るものではない。

## 初期容量の検査

第 3 案と第 4 案について JIT 無効で計時とは別に、
[観測時の最大レジスタ数](registers.rs)と[通常実行時の確保](reserve.sh)を調べた。
確保のドライバは[以前の実装](../2026-12-31-node-storage/alloc.rs)の予熱を除き、
各プログラムの .out から読み込んだ期待値と照合する。Program::run の最初の 1 回。
システムアロケータへの要求だけを含む。再確保は新しいサイズの全量を数え、
ピークは計測開始後の生存バイト数の最大増分。スタック、確保器の管理領域、
マッピングは対象外。観測用の経路と通常の経路で通る命令が異なる場合がある。
[集計](reserve.py)ではグループ別に比較し、グループ間の重複は取り除かない。

## 再現

Git 履歴を含むリポジトリのルートで未作成の出力先と利用可能な CPU を指定する。
上記のほかに GNU time、binutils、taskset、C コンパイラを使う。Wasm は
wasm32-unknown-unknown、wasm-bindgen 0.2.130、Node 26.14.0 で検査した。

```bash
here=notes/verification/2027-01-01-portable-loop
bash "$here/replay.sh" /tmp/yuami-growing 6 10
bash "$here/replay.sh" /tmp/yuami-growing-first 6 10 initial
bash "$here/replay.sh" /tmp/yuami-growing-isolated 6 10 isolated
bash "$here/replay.sh" /tmp/yuami-growing-direct 6 10 direct
python3 -B "$here/reserve.py" /tmp/yuami-growing-direct/reserve /tmp/yuami-growing/reserve
bash notes/verification/2026-12-31-dense-requests/wasm.sh /tmp/yuami-growing-wasm
bash notes/verification/2026-12-31-short-entry/play.sh /tmp/yuami-growing-wasm
bash notes/verification/2026-12-31-portable-dispatch/play.sh /tmp/yuami-growing-wasm
bash notes/verification/2026-12-31-first-vm/play.sh /tmp/yuami-growing-wasm
bash "$here/play.sh" /tmp/yuami-growing-wasm
(cd lean && lake env lean --trust=0 -DwarningAsError=true "../$here/Append.lean")
```

[一括手順](replay.sh) は個別に実行した工程をまとめたもの。実測では専用の
ビルド先で既存の依存を再利用した。4 案で基準版と追加対照のバイナリを共有した。
入力の一致、基準版に差分を当てたソースの一致、シェル構文、CSV からの再集計を検査した。
一括手順の先頭からの再計時、ブラウザ UI の操作は行っていない。

## 正しさの検査

[回帰テスト](../../../crates/yu-core/tests/cps_runtime/ssa/memory.rs)では
同じ反復を異なる初期列と変位で呼ぶ場合、追加後の値の桁あふれ、
添字を求める加算だけが桁あふれする場合を追加した。
[内部のテスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/ssa/portable/block/append/tests.rs)
は読み出し元の切り替え、4,097 回の引数の同時更新と長さ、上限超過、
複数の書き込みや判断できない読み取りの拒否を調べる。

[11 本の検算](plain/streams-jit.tsv)では
[Script と通常・観測の両レジスタ実行](../2026-12-30-indexed-sums/check.rs)を照合する。
[反復の観測](../2026-12-31-loop-handoff/steps.rs)と計時は別にした。
Wasm では [Playground の run と rerun](../2026-12-31-dense-requests/play.cjs) と
別の検算用関数の出力を調べた。5 集合の 54、31、12、5、11 本、
同一ソースの重複を除き 108 本。今回加えた入力の出力は
[streams-play.tsv](streams-play.tsv) にある。

[Lean の補題](Append.lean) は列の位置と長さに関する 4 件。
個別の公理検査ではいずれも propext だけを用いた。
Rust の変換の正しさや処理系全体の健全性を主張するものではない。

検算の追加分は次の過去の表に照合した。計時用の呼び出しとは分けて行う。

| 入力 | 件数 | 比較するもの |
|---|---:|---|
| [窓](../2026-12-31-short-setup/windows.tsv) | 44 | 列を読む範囲 |
| [版](../2026-12-31-loop-handoff/versions.tsv) | 84 | 更新前後の参照 |
| [接頭部](../2026-12-31-ordered-stores/prefixes.tsv) | 132 | 更新の順序 |
| [再開](../2026-12-31-resumed-loops/shots.tsv) | 360 | 継続と書き込み |
| [読み取り](../2026-12-31-dense-requests/reads.tsv) | 36 | 効果要求に渡す値 |
| [条件](../2026-12-31-portable-dispatch/guards.tsv) | 72 | 分岐と停止 |
| [深さ](../2026-12-31-ordered-stores/depth.tsv) | 312 | 26 本で 12 段階の成功・失敗 |

## 計時の集計

[計画](plan.md)に従い、各案で追加の入力 16 組、前回と共通の 22 組、別 CPU で
短い処理の追試 4 組。各組で Python のドライバ 1 回と両版を 3 セッションずつ。
meter.tsv はドライバ単位の経過秒と終了状態。合計は計時器の起動を含む。
ビルド、Callgrind、配置検査、計時と分けた検算は除く。

| 案 | 計時プロセス | 秒 |
|---|---:|---:|
| [第 1 案](initial/results.tsv) | 294 | 59.38 |
| [第 2 案](isolated/results.tsv) | 294 | 117.64 |
| [第 3 案](direct/results.tsv) | 294 | 86.91 |
| [第 4 案](results.tsv) | 294 | 38.79 |
| 合計 | 1,176 | 302.72 |
