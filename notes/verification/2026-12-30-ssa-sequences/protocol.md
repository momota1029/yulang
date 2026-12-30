# 再現手順と検証範囲

[結果](README.md) と [比較方針](plan.md) を参照。

## 構成

Linux、Intel Core i7-12700、rustc 1.100.1、Python 3.14.4、Node 26.14.0。
通常は `syntax,pdf`、機械語生成ありは `syntax,pdf,jit`。いずれも Cargo.lock 固定の release。
基準の `e69a7de56c` のソースに `a411ec6814` の `crates/yu-core/src` の差分を適用した。
ディスクキャッシュを無効にし、主比較と日常例は論理 CPU 6、短い再帰の比較とプロファイルは
論理 CPU 4 に固定した。同じホストでは別のビルドも動いた。

リポジトリのルートで新しい出力先を指定する。Wasm 検査には `wasm32-unknown-unknown` と
`wasm-bindgen-cli` 0.2.130 が要る。[一括実行](replay.sh) は版ごとに別のビルド先を使う。
実測時は各構成の既存依存を再利用し、ランタイムを再ビルドして測定器をリンクした。
重複した依存があったため、外部の日常例用ドライバでは Cargo の指紋が一致する `mimalloc` を、
Wasm の検査器では今回生成した `yu_core` を選んだ。

```bash
bash notes/verification/2026-12-30-ssa-sequences/replay.sh /tmp/yuami-sequences 6 4
```

## 計時

[入力](cases/) と [Python 参照実装](rivals.py) から 32,771 回・131 回のプログラムと
期待値を作る。`arr` は 8 要素、その他の小さな表は 64 要素。`length`、`loop_list`、
`through`、`hoisted`、`via_partial` は反復数と同じ長さの入力列を生成する。
`nestdep` は固定 10 回の内側の読み出しを含む。`tally` は各回で同じ関数を次の呼び出しに渡す。
新経路の各例の計算量は 1 反復あたり定数個の演算と読み出しからなる。作業用の数値列は
1 回の実行で合計 4,096 要素までで、入力列の作成と保持は別途必要になる。

- [計時器](../2026-12-30-ssa-adoption/bench.rs) を 4 構成とも `--cfg measured` でリンクした。
  毎回新しい VM で `evaluate_ssa` を呼ぶ。起動、Prelude、ソースのコンパイル、検算は計時外。
  VM 実行、計画作成、機械語の生成、結果の出力作成を含む。コンパイル済みプログラムと
  スレッド内の生成済みコードは同じプロセス内で共有する。最後に `run` でも答えを照合する。
- [比較](measure.py) は入力・構成ごとに別プロセスを起動し、6 構成の順序を 4 組で交互に反転。
  Yuami は 4 回予熱、4 回本測定。初回の値は予熱の 1 回目を使う。予備測定で旧通常の `tally` が
  約 13 秒だったため、旧版のこの例だけは各組の初回を記録した。Python と [Node](rivals.js) は
  12 回予熱、12 回本測定。各言語の整数の表現は異なるが、この入力の整数演算はすべて
  2 の 53 乗未満に収まる。Python と Node では結果の文字列化は計時外。`send` は状態と返信を
  同じ順に更新し、言語固有の効果や継続は実装していない。Node の長い列の生成には `Array.from` を使った。
- [生値](paired.csv) は ns。各組の本測定の中央値を取り、その 4 値の中央値・最小・最大を ms で
  報告した。幾何平均は各入力の旧中央値 / 新中央値を集約した。旧版のウォーム値がない
  `tally` は初回の集約からも外した。
- [短い再帰](scaling.py) は 1,024、2,048、4,096、8,192 反復、通常版 2 構成、
  交互に 4 組、1 回予熱、3 回本測定。[生値](scaling.csv) は ns。
  別に旧通常で 8,192 反復をプロファイルした。以下は一括実行後の出力先で実行できる。

```bash
cd /tmp/yuami-sequences
taskset -c 4 perf record -q -o tally.perf -F 489 -e cpu-clock:u -- ./measure-base-plain scale/8192.yu 2
perf report -i tally.perf --stdio --no-children --percent-limit 1.5 -s symbol
```

## 日常例と予算

- [以前の実行器](../2026-12-30-ssa-adoption/interleave.py) を使った。追加データがある環境では
  `V2` を `~/.cache/yuami-bench-2026-12-30/v2`、`EVIDENCE` を `~/yulang-evidence-20261230`
  として既存の 16 本を再生成できる。これらがなければ日常例のみ省く。
- 4 実行器を交互に呼び、1 組あたり各 24 標本の中央値を取る。2 組予熱後の 8 組を集計した。
  最初の比較で通常版に後退が見えたため、同じ設定で 3 セッションを追加した。
  [集計](daily.py) は各セッションの 8 値の中央値から新版 / 旧版の比を求める。
  [1](interleave.csv)、[2](interleave-2.csv)、[3](interleave-3.csv)、[4](interleave-4.csv) の
  全セッションを残した。通常版の 7 例は [Callgrind](instructions.sh) でも 1 回予熱後の
  1 回の実行区間を比較した。命令数と実時間は別の指標である。
- [計時の外枠](meter.tsv) は対象、経過秒、終了コード。予備 1、プロファイル 1、主比較 360、
  短い再帰 32、日常例 16、命令数比較 14 の計 424 起動、合計 458.36 秒。
  ビルドと計時外の正しさの検査は含めない。

## 正しさの検査

- [既存の比較](../2026-12-30-ssa-adoption/verify.sh) は従来の 311、156、10 例の
  Script・通常実行・観測実行の比較を含む。深さの検査は各構成 3,732 + 2,040 件。
  既存の 120 例の経路表も比較した。
- [今回の検査](check.sh) は各構成で新しい 15 例の 131 回版を Script、通常実行、観測実行で比較し、
  12 段階の深さについて計 180 件を照合した。32,771 回版では通常の入口での経路を計数し、
  観測実行と一致することを確かめた。両サイズとも CLI 実行と参照出力を比較した。
- [Wasm の検査](../2026-12-30-ssa-adoption/wasm.sh) は Node 上で新規 15 例の 131 回版・32,771 回版と
  既存 15 例について、レジスタ実行の初回・再訪と Playground の `run`・`rerun` を比較した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `yu-core` の既定機能なし・`ssa` 指定での check を実行した。
  通常版の 12 テスト群 1,369 件、JIT 版の 3 テスト群 720 件、関連するライブラリテスト 17 件を実行した。
  境界テストを強化した後で `cps_runtime` の通常版 667 件・JIT 版 672 件も取り直した。
- Lean は `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の 24 実行例。
  `Callback.column` の公理依存は `propext`、`fold`、`gather`、`tail` は `propext` と `Quot.sound`。
  監査出力に `sorryAx` はなかった。

公開前に `93fd7e5223` の上に実装を載せ直し、fmt、依存グラフ、workspace の check、
`cps_runtime` の通常版 667 件・JIT 版 672 件、Lean のビルド・監査・24 例を再実行した。
workspace では `Priced` と `letter` の未使用警告が出た。実行系の差分は計測したものと同一。
上記の比較と Wasm 検査は比較元を固定した版で行った。
