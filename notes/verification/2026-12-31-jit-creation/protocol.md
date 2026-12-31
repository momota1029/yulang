# JIT の作成処理の検証

[計画](plan.md)・[結果](README.md)・[再現用スクリプト](replay.sh)

## 測ったもの

旧版は `d76f82e6b3`。新版は旧版に `112068b23c~2..112068b23c` の
`crates/yu-core/src` の変更を適用する。リポジトリのルートで未使用の出力先と
Linux の論理 CPU 番号を渡す。

```bash
bash notes/verification/2026-12-31-jit-creation/replay.sh /tmp/yuami-create-results 6
```

- WSL2、Linux x86-64、Core i7-12700、論理 CPU 6、Rust 1.100.1、Cranelift 0.135.11。
  別のビルドと並行している。`YUAMI_CACHE=off YULANG_CACHE=off`、スタック上限 64 MiB。
  計時中はそれぞれの処理系で同一のスレッドを使う。スレッド内の生成済みコードの再利用は有効。
- 新旧の計時には `cargo build --offline --locked --release -j4 -p yu-core --features syntax,pdf,jit --lib`
  で yu-core を各回クリーンビルドした。両版とも JIT 有効。実測時は別々のソースのコピーと共通の
  依存物を使い、[実行用ドライバのリンク](../2026-12-30-map-and-text/link.sh)に
  `MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を指定した。
  再現手順では空のビルド先から始める。新旧ソースの `crates/yu-core/src` と入力一式について
  再現手順からの復元結果と実測用の内容を照合した。全体を通した再計測は行っていない。
- 時間は、入力となる Yuami のソースを検査してレジスタ命令に変換した後のもの。
  各回新しい VM を作る。機械語の生成・再利用とバッファへの出力を含む。
  プロセスの起動、型推論、Yuami からレジスタ命令までの変換は含まない。
  いずれも整数の答えを毎回照合する。

## 診断だけに使ったビルド

[計測位置の挿入](instrument.py)と[同じ関数の再生成](probe.rs)を旧版のコピーに加えた。
Cranelift は release、診断用 yu-core だけ `cargo rustc` の `-Copt-level=0 -Ccodegen-units=128`。
実行全体の新旧比較には用いない。1 プロセスで振替を 9 回実行した。
[機械語生成前の入力](input.clif)は 112 命令、23 ブロック。
[診断出力](probe.txt)の時間の単位は ns。

- `setup` は生成器とモジュールの準備。`entry` は最初の実行での中間表現の作成、
  `define_function`、`finalize_definitions` の各時間と、元の命令数、ブロック数、生成バイト数。
  比較用の中間表現の複製時間は除く。
- `compare` は同じ中間表現を使って生成する。組番号、内部の検証器の有効・無効、
  モジュール準備、宣言と複製、明示的な入力検査、関数定義、明示的な最終検査、
  実行可能にする処理、生成バイト数の順。`true` では Cranelift の内部検査を使い、
  `false` では必ず明示的に両端で検査する。組番号 0 は予熱、1〜9 では先行する条件を入れ替える。
  入力検査から最終検査までの 3 列を加算した。生成された機械語は毎回バイト単位で照合した。

## 独立の release 比較

- [振替の 32 回](../2026-12-31-row-updates/series.py)は新旧 3 組。新しいプロセスで
  [5,000 件の振替](../2026-12-30-ssa-callbacks/daily/bank.yu)だけを実行する。
  1 回ずつ交互に実行し、先に動かす版も入れ替える。予熱を除かず、初回からの累積時間も記録する。
  [生値](series.csv)・[集計](series.txt)。
- [異なるプログラムの生成](builds.py)は、[計測ドライバ](builds.rs)を新旧 3 組のプロセスで動かす。
  プログラムごとに新旧を交互に実行。毎回先行する版を替え、2 組目では予熱後の入力順を反転する。
  [先頭](inputs.py)の振替は乗数 37 で、最初に機械語を生成するため、後続の 12 例と区別する。
  乗数ごとに 16 回実行し、初めの 7 回は機械語での行更新が 0 回、
  残り 9 回は 5,000 回ずつであることを検査する。各乗数の期待値は Python で求めた。
- 同じ比較で[再帰とコールバックの 13 例](../2026-12-31-recursive-callbacks/cases.py)と
  [効果を含むループの打ち切り](../2026-12-30-ssa-native-reuse/batch.yu)を
  それぞれ 48 回ずつ実行する。`build_ns` は木の走査と SSA ループの生成に成功したときの
  報告値の合計。`builds` と `bytes` もこの 2 種類のみの合計で、振替の行更新は含まない。
  `first_event_ns` は行更新の最初の機械語実行または上記の最初の生成を含む回全体、
  `tail_ns` は末尾 7 回の中央値。`steps` は機械語での走査、SSA ループ、行更新の合計。
  [生値](builds.csv)で新旧の初回位置、反復数、生成数を照合する。
  [集計](builds.txt)は各入力とセッションの組について時間比を求め、中央値・最小・最大と
  短縮した組数を表示する。時間比の中央値は新旧の中央値を割った値とは一致しないことがある。
- [日常例 16 本](../2026-12-31-call-windows/protocol.md)は
  [既存の計測器](../2026-12-31-recursive-code/measure.py)で 3 セッション。
  入力順は 2 セッション目に反転。各入力で 4 回ずつ新旧を切り替えて、16 回予熱、
  16 回ずつ 6 組の本測定。組の中央値の中央値で各セッションを比較する。
  [生値](daily.csv)・[集計](daily.txt)。

## 正しさの検査

- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine::lanes::native:: cps::program::machine::lanes::cycles:: cps::program::machine::lanes::stateful:: cps::program::machine::walk:: cps::program::machine::direct::integer::native:: cps::program::machine::ssa:: --test-threads=2`
  は 84 件が通った。戻り値の不足を検証の両設定で拒否する例を含む。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2`
  は順に 694、18、30、11 件が通った。`cargo fmt --check`、`cargo xtask check-graph`、
  `cargo check --workspace --offline --locked -j2` も通った。組版の `Priced` と `letter` に既存の未使用警告があった。
- `lean/` から `lake env lean --trust=0 ../notes/verification/2026-12-31-jit-creation/Divisor.lean`。
  [固定した除数に関する補題](Divisor.lean)の使用公理は `propext`、`Classical.choice`、`Quot.sound`。
  [既存の除算の定理](../../../lean/Yulang/RegisterLoops.lean)を適用した。
  定数の抽出、Rust と Cranelift の変換全体の正しさを証明するものではない。
- JIT 無効時の処理や Wasm の計測、ワークスペース全体のテスト、Lean 全体の再ビルドは行っていない。
- 計測した新版の release ライブラリに [既存の cps_runtime をリンク](release.sh)して実行した。
  テスト側の最適化は無効、ライブラリ側は release で 694 件が通った。
- [除算の 8 例](guards.py)、再帰とコールバックの小さい 32 例、[途中終了](../2026-12-31-row-updates/leave.yu)、
  [継続の再開](../2026-12-31-row-updates/resume.yu) の計 42 例を
  [Script と通常 VM と観測 VM](../2026-12-30-indexed-sums/check.rs)で照合し、
  新旧の[結果と診断](check.tsv)が一致した。
  [通常実行](steps.tsv)の `local_native_steps` は行の更新を数えるが、
  スカラーのループでは観測時にしか加算されない。
  そこで新版で [観測 VM](observe.rs) の[反復数](observe.tsv)も検査した。
  33,001 回目に最小整数を −1 で割る例で、定数と動的な除数の両方で機械語による
  完了は 33,000 回、通常実行への復帰は 1 回だった。−7 では最後まで機械語で完了した。

## 振れと後退の追試

- 振替単独の[追加 3 組](repeat.csv)は[同じ手順](repeat.txt)。
  [集計器](summary.py)で 6 組の実時間とプロセス CPU 時間の[中央値と範囲](summary.txt)を求めた。
- [1 回ずつ新旧を交互にした比較](follow.py)は
  [前回の計測器](../2026-12-31-call-windows/alternate.py)で各入力 16 回予熱、16 回ずつ 16 組。
  新旧の比を実行ごとに取り、各組の中央値、16 組の中央値、3 セッションの中央値を求めた。
  入力順は 2 セッション目で反転。生値と集計は [1](follow-0.csv)（[集計](follow-0.txt)）、
  [2](follow-1.csv)（[集計](follow-1.txt)）、[3](follow-2.csv)（[集計](follow-2.txt)）。
- [ログ集計](../2026-12-30-ssa-callbacks/daily/log.yu)で新旧 1 プロセスずつを
  [Callgrind 3.26.0](log.sh)で調べた。各 2 回の実行で出力は 52,795。
  [取り出した](log_counts.py)[命令数と予測器のシミュレーション](log.tsv)は呼び出し先を含む。
  `evaluate` は生成と集計の両方で呼ばれる。計測器上の時間と実 CPU の時間を比較していない。
- [計測コマンド](meter.tsv)は測定名、秒数、終了コードの順。処理系は診断 1、単独 12、
  異なる関数 6、日常例 6、交互 6、ログ診断 2 の計 33 プロセスで、合計 42.06 秒。
