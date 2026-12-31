# 読み取りの計測と照合

[結果](README.md)・[計画](plan.md)。Linux x86-64、Intel Core i7-12700、rustc 1.100.1、
Python 3.14.4、Node 26.14.0、Valgrind 3.26.0。計時は論理 CPU 6 に固定した。
ほかのビルドとテストが同時に動いている。

基準は `208531b80f`、候補は同じ版に `3734e73c3a` から `b6b4e5641f` までの
`crates/yu-core/src` の差分を加えたもの。両方とも
`cargo build --release --locked -p yu-core --features syntax,pdf,jit
--lib --bin yuami` で yu-core を構成ごとにクリーンビルドし、互換な依存を再利用した。
リポジトリのルートから[再現スクリプト](replay.sh)に未使用の出力先と論理 CPU を渡す。

```bash
bash notes/verification/2026-12-31-recursive-projections/replay.sh /tmp/yuami-recursive-projections 6
```

`FIRST=1` で、先頭行の更新と捕捉した組の分解を加える前の初版を再現する。
`PLAY=1` で Wasm も調べる。Wasm には `wasm32-unknown-unknown` と
wasm-bindgen-cli 0.2.130 を使った。

スクリプトは一時ディレクトリの中でビルドし、終了時に削除する。日常例には `V2/ev` を使う。
`V2` の既定値は `~/.cache/yuami-bench-2026-12-30/v2`。この入力がない場合は日常例を
省略する。実測では [CLI と同じアロケータでのリンク](../2026-12-30-map-and-text/link.sh) に
`MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を指定した。再現スクリプトの
新しいビルド先で該当するファイルが一つだけなら指定は不要である。

## 比較の手順

- [前回](../2026-12-31-recursive-code/protocol.md)と同じ主な 13 本、負荷の高い 12 本、
  短い 13 本と日常例 16 本に、[新しい 8 本](cases.py)を加えた。新しい例では外部の組、
  途中終了、子の共有、根の交替と更新、単発実行、幅の広い組と複数の構成子を調べた。
- [実行器](../2026-12-30-map-and-text/driver.rs) は `RunInput` で CLI と同じ実行経路を選ぶ。
  コンパイル済みプログラムを保持し、毎回新しい VM で木の構築、すべての走査と出力バッファへの
  書き込みを計測する。ファイルの読み込み、型検査、レジスタへの変換は計時外である。
  実行中の機械語生成、読み取りの記録と破棄は計時に含める。
- [計測](measure.py)は[前回の集計器](../2026-12-31-recursive-code/measure.py)を使う。
  新旧の 2 プロセスを 4 回ずつ交互に実行する。16 回の予熱と 6 組 × 16 回の本測定を
  1 セッションとし、起動し直して 3 セッション測る。全実行で答えを照合する。
  本測定では組内の中央値、6 組の中央値、3 セッションの中央値を順に求める。
  `speedup` は新旧の中央値の比（旧 / 新）、最小と最大は各セッションでの比の範囲。
  `total_speedup` は予熱込みの 112 回分の合計について、3 セッションの中央値同士の比。
  表の末尾 3 行は各セッション内で入力ごとの比を幾何平均したもの。
- [他言語](../2026-12-31-recursive-callbacks/reference.sh) は同じ訪問順、関数引数を使い、
  効果の状態を変数で、打ち切りを例外で表した。計時区間に出力と検算は含めない。
  各言語 3 プロセス、各 16 回の予熱と 6 組 × 16 回の本測定。時間帯が異なるため小差の
  順位は判断しない。

## 経路の確認

[内訳](probe.tsv)は[専用の実行器](probe.rs)で調べた。各プログラムで 112 回とも
出力と完了した走査の命令数を初回と比較する。`first_build` は最初に機械語を生成した回、
`builds`、`build_ns`、`bytes` は全回分の生成数、時間、バイト数である。
`cold_calls` は初回、以降は 112 回目に限った値である。`decoded` は破棄した試行も含む
Rust 側の読み取り回数、`replayed` は機械語で完了した走査が記録から読んだ回数である。
`restarts` は経路の変化や記録不足で最初から読み直した回数で、機械語で完了できず解釈を
試みる `misses` と分けて数えた。

さらに [二度だけ実行する検査](reads.rs) を新旧それぞれ Callgrind で動かし、
[呼び出し回数を抽出](calls.py)した。最初は走査を解釈し、次に機械語を実行する。
同じ入出力で 160 走査、40,640 応答、406,720 命令であることを照合する。
ここでは命令数を比較するための VM のカウンターと、実際の Rust 関数への呼び出しを区別する。

## 入出力の照合

- [比較用の検査](../2026-12-30-map-and-text/check.sh)では、各版で 65 本を Script、
  レジスタ実行と観測付き実行に渡し、[結果](outputs.tsv)を照合する。
  CLI の `yuami run --depth 65536` でも独立に生成した出力と照合する。
- そのうち 52 本は、上限を 0〜9、12、16 とした実行を加える。レジスタ実行と
  観測付き実行で、出力またはエラーが一致することを調べ、624 件の結果を新旧で比較する。
- [継続の検査](../2026-12-18-resumptions/run.py)は `--jobs 2` で行う。
  [Wasm の検査](../2026-12-30-map-and-text/play.cjs)には Node を使い、Playground の
  `run` と `rerun` の両方を基準版の結果と照合する。ブラウザの UI は含めない。

65 本の各実行経路と CLI、深さの検査 624 件、継続の比較 592 組、Wasm 65 本の
初回と再実行がすべて一致した。Wasm は型推論の並行変更を取り込む前にビルドを開始した。
比較用の release 版は基準版と今回の差分から独立に構成し、計測したソースと
再現スクリプトが復元したソースが一致することを確かめた。

## 実装の検査

`d328695ef1` に取り込んだ状態で Rust と Lean を検査した。
`cargo check --workspace` と Wasm のビルドでは、組版の `Priced` と `letter` に
未使用の警告が出た。

- `cargo test -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine::walk::tests` の
  27 件が通った。[新しい 6 件](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/walk/tests/compiled/projections.rs)
  では機械語を生成したことを確認し、根と子の交替、途中終了、外部の組、別の子への経路変更で
  読み直しの回数と答えを照合した。同じコマンドで `--features syntax,pdf` とした
  通常版でも 13 件が通った。
- `cargo test -p yu-core --features syntax,pdf,jit --test cps_runtime --test script_handler_state --test script_resumed_hygiene`
  の計 727 件、`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が通った。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の実行例 24 本が
  通った。[NativeProjections](../../../lean/Yulang/NativeProjections.lean) の `reset`、`rewind`、
  `read_exact`、`block_exact`、`execute_exact`、`dispatch_exact`、`same_path` の依存公理は
  `propext` と `Quot.sound`。`refresh` は `propext` のみ。仮定と対象外の部分は[設計](../../design/2026-12-30-continuation-arguments.md)
  に記した。
- 機械語生成に関係する変更は 64 ビットの `jit` 構成に限る。通常版の速度、組版速度と
  ワークスペースの全テストは検査範囲に含めていない。

## 計測枠

[実行時間](meter.tsv)の各行は外側のコマンド名、秒数、終了コードである。
`last-` 以降が、初版で遅くなった 2 本を修正した後の実行に当たる。

| 実行 | 計時対象のプロセス数 |
|---|---:|
| 初版の 5 系列 × 3 セッション × 2 処理系 | 30 |
| Python と Node 各 3、経路検査 1、Callgrind 新旧各 1 | 9 |
| 修正後の 5 系列 × 3 セッション × 2 処理系 | 30 |
| 修正後の経路検査 1、Callgrind 新版 1 | 2 |

基準版の Callgrind と他言語は初版の結果を共用した。合計 71 プロセス、
計測器を含む経過時間の合計は 118.99 秒で、[計画](plan.md)の範囲内だった。
処理系と検査器のビルド、計時を伴わない検算は含めていない。
