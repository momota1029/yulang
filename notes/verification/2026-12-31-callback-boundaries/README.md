# 高階引数を再帰で渡すときの実行時間

[設計](../../design/2026-12-22-cps-runtime.md#関数値に積む引数の保護をまとめる)・[計測計画](plan.md)・[入力と期待値](cases.py)

次の `run` では、`f` に渡す関数が同じでも、引数を受け取るたびに新しい境界ができる。
どのハンドラが見えるかは効果を呼ぶ場所で決まり、途中の境界だけを出る場合もある。
このため、許可が同じというだけで一つの境界に置き換えることはできない。

```yu
my run f i s =
    if i < 2048: run f (i+2) (s+f i)
    else: s
my bump i = i+1
say: run bump 0 0
```

従来の VM は関数を呼ぶたびにそこまでの境界を順に読んでいた。この例では
1,024 回の呼び出しで 524,800 個になる。[変更後の実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/value/boundary.rs)
では同じ許可を持つ等差数列を関数値にも保存し、個数と両端を使って処理する。
引数が関数のときは列の順と向きをともに逆転し、同じ関数が戻るときは対応する部分を相殺する。
同じ列を持つ別の関数値は書き換えない。許可や間隔が変われば列は分かれ、効果の探索でも
一つの区間で覆えると分からないときは個別に調べる。任意の再帰について線形時間を保証するものではない。

## 比較方法

リポジトリのルートで [replay.sh](replay.sh) に未使用の出力先と論理 CPU を渡す。
日常例を含める場合は `V2` に元の比較資料の `v2` ディレクトリを指定する。

```bash
bash notes/verification/2026-12-31-callback-boundaries/replay.sh /tmp/yuami-callbacks 6
```

基準は `0015257fac`、候補はその版に `ae2a131264` の `crates/yu-core/src` の差分を加えたもの。
この手順で再構成したソースと実際に計測するソースを照合した。両版とも JIT を有効にし、
`cargo build --release --locked -p yu-core --features syntax,pdf,jit --lib` で
yu-core をクリーンビルドした。CSV の `base` と `jit` は旧版と新版を表す。
[実行器](../2026-12-30-map-and-text/driver.rs)のリンクには CLI と同じ mimalloc を使った。
実測では `MIMALLOC` に `libmimalloc-f291bfb0a7413c49.rlib` のパスを指定した。

WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6、rustc 1.100.1、Python 3.14.4。
ディスクキャッシュを無効にした。`RunInput` が選んだプログラムを保持し、毎回新しい VM で
計算と出力バッファへの書き込みを計時した。起動、読み込み、構文解析、型検査、レジスタ命令への
変換は含めず、実行中の機械語生成は含めた。別のビルドも並行していた。

[計測器](measure.py)は各入力で新旧を交互に動かし、最初の 1 回を除く 5 回の中央値を取る。
プロセスを起動し直して 3 回繰り返し、各版の中央値同士の比と各回の比の範囲を別々に示す。
`first` は予熱時の実時間、`cpu` はプロセス CPU 時間による倍率である。

## 結果

実時間の単位は ms。倍率は旧版の時間を新版の時間で割った値である。
[全 17 本の集計](pairs.txt)と[初回を含む個々の計測値](pairs.csv)に詳細を示す。

| 1,024 回の呼び出し | 旧版 | 新版 | 倍率 | 3 回の比の範囲 | CPU 時間の倍率 |
| --- | ---: | ---: | ---: | ---: | ---: |
| `step` 引数の関数を呼ぶ | 14.069 | 0.291 | 48.3 | 33.1–48.3 | 48.1 |
| `pair` 二つの部分適用を交互に呼ぶ | 29.735 | 0.733 | 40.6 | 35.2–46.5 | 40.5 |
| `repay` 関数を渡して、その戻り値を呼ぶ | 53.529 | 0.750 | 71.4 | 59.2–88.9 | 71.0 |
| `request` 毎回 `ask::get` で要求し、再開する | 70.045 | 0.744 | 94.1 | 87.4–97.1 | 92.1 |

64、256、1,024 回と増やすと、`step` は旧版 0.092、1.049、14.069 ms、
新版 0.032、0.116、0.291 ms だった。`request` は旧版 0.182、3.594、70.045 ms、
新版 0.028、0.213、0.744 ms となった。この 4 系列は反復の刻みが 2 である。
[経路の観測](probe.tsv)では新版の 1 回目と 8 回目のどちらでも、これらの SSA と
局所ループの実行ステップは 0 だった。`requests` 列は SSA 内の要求数だけを数える。

他の形で同じ差は出なかった。`ask` を明示した `visible` は 0.542 → 0.544 ms、
開いた効果行の `open` は 0.371 → 0.393 ms だった。これらは旧版から速い。
保存した継続を 32 回呼ぶ `shots` も 1.238 → 1.267 ms で、いずれも 3 回の比が
1 をまたぐ。許可の異なる二つの引数を渡す `mixed` は 0.091 → 0.072 ms だった。
刻み 1 の `unit` は 8 回目に 8,192 ステップすべてが SSA の機械語経路を通った。

### 対照の追試

日常例 16 本は[前回の手順](../2026-12-31-recursive-code/measure.py)で 16 回の予熱後、
16 回ずつ 6 組を実行した。実時間の倍率の幾何平均は 0.979、0.971、0.983 だった。
[集計](daily.txt)と[組ごとの記録](daily.csv)には初回と合計も残した。

新旧を 1 回ずつ交互に実行する[追試](control.txt)では、各回の比を 16 組ずつまとめた。
[記録](control.csv)の `ratio` と `cpu_ratio` は各 16 組の中央値であり、各入力について
8 個の中央値をさらに中央値にまとめた。日常例の幾何平均は 0.992 と 0.992、
CPU 時間では 0.991 と 0.991 だった。`harmonic` は 1.043 と 0.975、`route` は 0.950 と
0.998、別枠の `unit` は 0.973 と 1.012 で、当初見えた大幅な後退は再現しなかった。
一方、口座の更新 `bank` は 0.959 と 0.957、木の挿入 `bst` は 0.971 と 0.975 だった。
日常例全体では小さな悪化が残る。採用の根拠は保護の列が長くなる入力での改善である。

[計時したプロセス](meter.tsv)は新旧の実行器が合計 16、比較の経過時間は合計 24.60 秒。
[日常例の生成](../2026-12-30-ssa/controls.py)には手元の `v2/ev` を使った。
元の比較資料がない環境では、この対照と追試は省かれる。

## 実行結果と境界の検査

- 新旧ともに 17 本がレジスタ実行を選び、初回も含む 612 回の[出力](outputs.tsv)が
  独立に作った期待値と一致した。別途 [Script と VM の照合](../2026-12-30-indexed-sums/check.rs)と
  [深さ上限の照合](../2026-12-30-everyday-integration/depth.rs)を実行した。
  17 本 × 12 上限のうち 187 件が正常終了、上限 0 の 17 件が `Depth` だった。
  通常版・観測版の結果は各版内と新旧間で一致した。
- [回帰テスト](../../../crates/yu-core/tests/cps_runtime/callbacks/boundaries.rs)で、
  再帰関数に渡した関数が実引数をそのまま返すとき、従来の Script だけが外側の
  `7` を選ぶことが分かった。引数由来の横断を相殺すると内側の `30` が見える。
  これは[非再帰の場合の期待値](../../../crates/yu-core/tests/script_resumed_hygiene.rs)
  および `SignedCallback.roundtrip` に対応する。候補が一つで、逆向きの横断が
  残る結果を合流用のスロットに入れずに返すようにした。候補が複数の場合は従来どおり。
  この修正は計時対象に含めていない。修正後のデバッグ版では 17 本を再照合し、
  さらに深さ 0、1、2、3、8、17、33 で恒等関数、新たに返す関数、実引数を閉じ込めた
  関数の結果が各々 30、7、37 で Script・通常 VM・観測 VM ともに一致した。
- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --lib -- cps::program::value::boundary::tests cps::program::machine::evidence::guards::tests`
  は 6 件、`--features syntax,pdf` でも 6 件が通った。共有された値の保持と 5,252 通りの
  削除区間、組の中の関数、間隔や許可の違う横断の相殺を含む。
- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2`
  は 689 + 18 + 30 + 11 件が通った。JIT 有効のデバッグ版 CLI で
  [継続の照合](../2026-12-18-resumptions/run.py)を `--jobs 2` で実行し 592 組が通った。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked -j2`
  が通った。組版の `Priced` と `letter` について既存の未使用警告がある。Wasm の実行は今回未確認。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例 24 本が通った。
  [CallbackRuns](../../../lean/Yulang/CallbackRuns.lean) の `outer` と `fixed` は `propext`、
  `argument` と `repay` は `propext` と `Quot.sound`、`covered`、`leave`、`reverse_offset` は
  `propext`、`Classical.choice`、`Quot.sound` に依存する。`leave` は分割の正しさを、
  `repay` は一組の相殺を仮定する。Rust での分割位置の計算や実行系全体は証明の対象外である。
