# 制御命令を実行した区間で準備する

## 対象と不変条件

[前の調査](../2027-01-02-print-dispatch/README.md)で、多数の初期化命令がある原稿では、
一度も実行しない代入や二項演算を準備していることが分かった。
[今回の計画](plan.md)では、制御命令列のうち実行が届いた範囲で選択処理を準備する。
前回との間に標準ライブラリの数式組版が変わったため、基準版も作り直した。

- [Script の作成時](../../../crates/yu-core/src/effect/nominal/syntax/script.rs)に全命令の検査と
  集約処理の認識を済ませる。整数専用の WordPlan と再配置されたプログラムには適用しない。
  1,024 命令以下では短い処理のために区間管理を増やさず、従来どおり一括で準備する。
  これは今回選んだ実装上の境界で、最適値を調べたものではない。
- [命令列](../../../crates/yu-core/src/recursive/branch/vm/tape.rs)に 64 命令ごとに
  準備済みを表す 1 バイトを置く。[実行中](../../../crates/yu-core/src/recursive/branch/vm.rs)の
  Eval またはリスト選択で初めてその区間が必要になったら、レジスタに触る前に
  [既存の変換](../../../crates/yu-core/src/recursive/branch/vm/select.rs)を施し、同じ位置から
  実行する。変換後の単独の代入・二項演算と直後の分岐を処理する内側のループには
  区間の判定を置かない。初期化式が非公開かの判定には手元の出力表を再利用する。
  リストも Local だが、検査済みの Eval の宛先はスカラーに限られる。
- 区間をまたぐ同種の初期化で宛先が連続するとき、左右の未処理区間もまとめて準備する。
  まとめた処理の途中にジャンプしても、先頭と後続の両方が従来どおりに残る。
  端の判定は各境界につき高々 2 回、準備済みの領域に戻らない。全域が必要なら
  従来と同じく全命令を走査する。区間ごとの作業用バッファの確保と解放が増えうる。
- 実行中の共有参照を解放してから変換する。外側の実行が書き出し中に同じスクリプトを
  再度呼ぶ場合、外側は共有参照を保持する。内側は書き換えられなければ未変換の命令を
  そのまま実行する。変換中に利用者のコードは呼ばない。原稿の編集で変更される文字列、
  テストの入口を切り替えるジャンプは複製しない。遅延計算の先頭と終端は絶対位置のまま。
  コンパイラが領域末尾に置く Jump は一括処理を区切る。保存形式にも変更はない。

### 核との関係

核の計算、深さ、効果と継続の規則は変わらない。[Blocks.lean](Blocks.lean) の entire は
同種で連続した宛先を持つ列について、左右の切れ目がその連続性を満たさなければ、
途中の位置を含む区間が列全体を含むことを示す。either_entry は先行レジスタの分岐条件が
安定し、その読み出しに成功した場合の一括処理と再入時の逐次処理の一致で、
[ScriptBatches.select_exact](../../../lean/Yulang/ScriptBatches.lean) を使う。
Lean 4.35.0 で検査。前者は propext と Quot.sound に依存し、後者は公理への依存なし。
Rust の境界検出、命令の認識、借用、継続の退避処理全体とモデルの対応は未証明。

### 継続を保存するときの範囲

一括書き込みの点検で、変更前から存在した範囲外参照を見つけた。
[回帰テスト](../../../crates/yu-core/src/recursive/branch/vm/handlers/locals/tests.rs)だけを
基準版に追加すると、0..12 と 20..32 を捕捉して 0..4 に書くとき、長さ 4 のスライスから
0..12 を保存しようとしてパニックになった。書き込み先と保存の対象は一致するとは限らない。
[Choices::write_prefix](../../../crates/yu-core/src/recursive/branch/vm/choices.rs) は、
書き込み範囲の検査後にレジスタ全体を保存処理に渡し、書き込み用には従来と同じ長さの
スライスを渡す。選択、行選択、組み込み演算で共通化した。全体のコピーは行わない。

## 結果

準備の走査量と配布用 CLI の総命令数が両原稿で減った。本文では起動から PDF 保存までの
短縮を負荷が低い回の全組で確認した。数式では初回の実行に移った費用が準備の短縮を
上回り、再実行で同じ差は見えなかった。本文の改善と両原稿での仕事量の削減を理由に
採用したが、数式の初回実行と最大 RSS の増加は課題として残る。

### 起動から PDF 保存・終了まで

[本文 163 段落と別行数式 32 本](../2026-12-30-typesetting-costs/pages.py)。
[実時間](wall.csv)は ms、中央値 [最小, 最大]。各原稿で予熱 1 組、本測定 5 組。
Typst は書体と組版規則が異なるため参考値。

| 原稿 | 変更前 | 変更後 | 短縮した組 | Typst |
| --- | ---: | ---: | ---: | ---: |
| 本文 | 52.77 [52.22, 58.96] | 51.19 [51.12, 52.11] | 5/5 | 77.65 [76.13, 79.89] |
| 数式 | 81.12 [78.56, 94.16] | 81.67 [78.28, 86.84] | 2/5 | 75.62 [74.57, 80.10] |

これは並行作業が減ってからの 2 回目（負荷平均 6.59）。[1 回目](busy/wall.csv)は
負荷平均 15.26 で、本文 155.94 [117.25, 250.06] → 203.18 [116.26, 372.51] ms、
数式 206.45 [175.43, 406.57] → 199.07 [139.99, 262.85] ms。
[区間測定](busy/intervals.csv)でもリンクが 5.87～203.05 ms と変動した。
両回を混ぜず、以下は 2 回目を使う。計測順は組ごとに反転した。

### 初回と再実行

[区間ごとの CPU 時間](intervals.csv)は予熱 1 組、本測定 3 組。GDB で同じスレッドの
schedstat を読み、Script::new と Script::execute を測定した。単位 ms。
合計は各回で 2 区間を足してから集計した。デバッガによる影響を含む。

| 原稿 | 準備 | 初回実行 | 合計（変更前） | 合計（変更後） | 合計の短縮 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 本文 | 3.02 → 0.94 | 13.60 → 13.46 | 16.65 [16.07, 17.30] | 14.61 [14.25, 14.75] | 3/3 |
| 数式 | 2.94 → 0.97 | 40.74 → 43.64 | 43.69 [42.52, 44.08] | 44.61 [43.29, 45.38] | 0/3 |

[再実行](vm.csv)では検査済みのプログラムと描画器を再利用し、毎回新しい VM で
文書生成まで実行した。予熱 1 組、本測定 32 組。時間は 1 回あたりの実時間の中央値。
短縮率は組ごとの 1 − 変更後 / 変更前の中央値で、両版の中央値の比とは異なる。
[1 回目](busy/vm.csv)も含め、効果と集計は別のレジスタ実行経路を通る対照。

| 入力 | 変更前 (ms) | 変更後 (ms) | 短縮率 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 本文 | 12.535 | 12.413 | −1.1% | 12/32 |
| 数式 | 41.310 | 41.138 | +0.9% | 20/32 |
| [表処理](../2027-01-01-vm-literals/rows.yu) | 3.0057 | 2.9732 | +1.3% | 21/32 |
| [回帰分析](../../../examples/22_variable_fit.yu) | 0.70911 | 0.70156 | −1.0% | 14/32 |
| [効果](../../../examples/10_effect_handler.yu) | 0.001185 | 0.001217 | −1.4% | 13/32 |
| [集計](../../../examples/15_grouped_moments.yu) | 0.013814 | 0.014207 | −3.0% | 7/32 |

### プロファイル

[GDB による区間の観測](spans.csv)と [Cachegrind の集計](counts.csv)は
各原稿・版でそれぞれ 1 起動。変更前は 170,469 命令を一括で調べていた。
変更後の区間の重なりは 0。最長は本文 320 命令、数式 448 命令。
準備量は group_selections が受け取った VM の命令数で、Ir は CPU の動的命令数。

| 原稿 | 変更後の準備量 | 走査を省いた割合 | 呼出回数 | group_selections の Ir | CLI 全体の Ir |
| --- | ---: | ---: | ---: | ---: | ---: |
| 本文 | 14,757 | 91.34% | 167 | 24,283,607 → 1,712,312 | 548,605,399 → 525,765,410 |
| 数式 | 41,573 | 75.61% | 395 | 24,283,607 → 5,625,164 | 813,140,838 → 794,949,416 |

CLI 全体の Ir は本文 4.16%、数式 2.24% 減った。一方、模擬した間接分岐の予測失敗は
本文 1,159,845 → 1,262,190、数式 1,740,604 → 1,884,021 と増えた。
これは実機の分岐カウンタではなく、数式の実時間との因果関係は未確認。
[perf](cpu.csv) は各原稿・版で 3 起動、task-clock:u、5,003 Hz、3 標本以上を掲載。
数式で run_session に 438/2,383 標本、変更後はインライン化した側の execute_with_roots に
388/2,050 標本が集まった。関数境界が変わったため、単独の関数の増減には使えない。
[区間測定](intervals.py)では両方に残る外側の Script::execute にそろえた。

### メモリ

最大 RSS の中央値は本文 98.63 → 101.52 MiB、数式 98.26 → 103.58 MiB。
どちらの回も全組で増加した。準備済みの印はこの命令数で 2,664 バイト。
[別の各 1 起動](memory.csv)で GDB から smaps_rollup を読むと、準備の直前に
RSS は既に本文 +3,104 KiB、数式 +2,540 KiB。VM 終了時の匿名メモリの差は
両原稿とも +4 KiB。main 終了時の差は本文 +4 KiB、数式 +2,056 KiB で
後者は匿名の巨大ページの差 +2,048 KiB を含む。最大 RSS が増えた原因は特定していない。

## 条件と検証

- Linux 6.18.58.1 x86-64 WSL2、Core i7-12700 の CPU 8、rustc 1.100.1、
  Typst 0.15.1、Valgrind 3.26.0。基準版は
  [ad8f5a6438](https://github.com/momota1029/yuami/commit/ad8f5a6438ac149b2096c1ff85dcaf737401d5f9)。
  比較版は同じ基準に継続の修正と区間単位の準備を加えた。
  どちらも scripts/release/build-checked.sh --bin yulang で syntax,pdf を有効にした。
  計測後に、編集用の可変参照を固定長スライスに絞り、復元時に遅延計算の末尾の Jump を
  検査するようにし、テストも調整・追加した。並行作業で変わった組版も含め、最終統合版の
  時間は未計測。[再現用](replay.sh)は計測時の実装差分だけを基準版に適用し、
  テスト用のコードは最終版を含む。ビルド識別子が変わりうる。
- 新規起動ごとに空の XDG_CACHE_HOME と同じ 8 書体を指定し、SOURCE_DATE_EPOCH を
  1800000000 に固定した。OS のページキャッシュは保持し、配布用の組版記録を使用した。
  [CLI](wall.py) は wait4 で CPU 時間とページフォルトも記録。
  [再実行用プログラム](../2027-01-02-print-dispatch/worker.py)では原稿用に空の保存先を
  入力・版ごとに設け、ほかの入力はキャッシュを無効にした。
- [計測枠](plan.md)内で合計 152 起動、計時合計約 86 秒。perf 12、Cachegrind 4、
  [走査区間](spans.py) 4、[メモリ](memory.sh) 4、CLI 72（Typst 24 を含む）、
  区間の CPU 時間 32、再実行 24。最初の区間用のシンボル取得失敗は起動前で、
  時間に含めた。ビルド、集計と正誤検査を除いた。
- [配布用記録](records.csv)の 6 件は長さと SHA-256 がすべて一致した。Yuami が出力した
  PDF 104 本は原稿ごとに SHA-256 が一致した。再実行用の 6 入力の結果も全組で一致した。
  計測に用いた変更後の CLI で[配布用の検査](../2027-01-01-print-restore/check-bundled.sh)
  2 件と通常のキャッシュ検査 15 件が成功した。
- [区間の回帰テスト](../../../crates/yu-core/src/recursive/branch/vm/select/tests/blocks.rs)は
  元の命令と保存後の命令の両方で、再入、途中へのジャンプ、区間をまたぐ選択、
  遅延評価の終端やリスト選択からの初回到達を検査する。
  [ee22a491b4](https://github.com/momota1029/yuami/commit/ee22a491b4131a7e0917b9662d1ba2dadc9a7e17)
  に変更を統合し、対象のライブラリテスト 222 件（release 計時用の 1 件を除く）、
  統合テスト 11 件、フォント指定の 2 件、既定機能なしの 13 件が成功した。
  Wasm はビルド検査のみ。未使用の Priced と letter の警告が出た。
  全テスト、ほかの OS での実行は未確認。

次の fonts は用意した 8 書体のディレクトリの絶対パスを指す。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 RUST_MIN_STACK=67108864
cargo test --locked -j3 -p yu-core --features syntax,pdf --lib -- script::cache:: script::document:: script::word_tests:: script::scalar_calls::tests:: script::control:: script::effects::emit::tests:: script::effects::shared::tests:: script::flow::strict_exit_replay:: script::rows::graph::certificate::check_collector_graphs script::tree_tests:: recursive::branch::image:: recursive::branch::specialize:: recursive::branch::vm::tests:: recursive::branch::relocation:: recursive::branch::vm::select:: recursive::branch::vm::word:: recursive::branch::vm::sum:: recursive::branch::vm::deferred:: recursive::branch::vm::handlers:: --test-threads=2
cargo test --locked -j3 -p yu-core --features syntax,pdf --test script_handlers --test yumark_chapters --test yumark_session --test cli_test_runner --test script_paper_inputs -- each_shot_restores_private_registers pending_work_survives a_junction_retries deferred:: repeated_math_after_edits a_deferred_figure one_test_and_one_initialization test_names_and_imported_dependencies repeats_share_the_answer the_initial_render_does_not native_metrics_preserve --test-threads=2
YUMARK_FONTS="$fonts" cargo test --locked -j3 -p yu-core --features syntax,pdf --test yumark_session -- --ignored repeated_math_after_edits a_deferred_figure --test-threads=1
cargo fmt --check
cargo xtask check-graph
cargo check --locked -j3 --workspace
cargo check --locked -j3 -p yu-playground --target wasm32-unknown-unknown
cargo test --locked -j2 -p yu-core --no-default-features --lib -- recursive::branch::image:: recursive::branch::specialize:: recursive::branch::vm::tests:: --test-threads=2
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2027-01-02-print-blocks/Blocks.lean)
```

## 再現

リポジトリのルートから実行する。保存済みの時間の集計は最初の 4 行。
最後の行は存在しない出力先に再計測する。BUSY=1 を指定すると 1 回目と同じ項目も
追加で測る。並行負荷は再現しない。Git の履歴、Cargo、Python 3.10 以降、Node、
書体、Typst、Poppler、nm、Python 対応 GDB、perf のユーザー空間の計測権限と
Valgrind が必要。GDB のスクリプトはこのビルドのシンボル、引数レジスタ、
Vec の配置、32 バイトの Step に依存する。各工程を個別に実行し、一括スクリプトは
構文と計測版ソースの復元を検査した。全工程の再実行は行っていない。

```sh
here=notes/verification/2027-01-02-print-blocks
python3 -B notes/verification/2027-01-01-vm-literals/summary.py "$here/busy/vm.csv" "$here/vm.csv"
python3 -B notes/verification/2027-01-02-print-inflate/summary.py "$here/busy"
python3 -B notes/verification/2027-01-02-print-inflate/summary.py "$here"
CPU=8 bash "$here/replay.sh" /tmp/yuami-print-blocks
```
