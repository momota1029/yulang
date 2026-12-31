# 実行条件と検証

[結果](README.md)・[計画](plan.md)・[再現用スクリプト](replay.sh)

## 測定

リポジトリのルートで、未使用の出力先と論理 CPU の番号を指定する。
比較用の一時領域は終了時に削除する。日常例は依頼者側の比較資料 `v2/ev` のうち
各プログラムの計時部分を[既存の手順](../2026-12-30-ssa/controls.py)で除いた。
[既存の 3 本](../2026-12-30-ssa-callbacks/daily/)と[残り 13 本](daily/)を合わせて
実測に使った全 16 本と一致し、再現のために外部の入力は必要ない。

```bash
bash notes/verification/2026-12-31-call-windows/replay.sh /tmp/yuami-windows 6
```

基準は `4db43df15c`、候補はそこに `ad049b3164~3..ad049b3164` の `crates/yu-core/src` の差分を
適用したもの。再構成したソースは実際にビルドしたソースと一致した。両版とも
`cargo build --release --locked -p yu-core --features syntax,pdf,jit --lib` で
yu-core をクリーンビルドした。CSV の `base` と `jit` は旧版と新版を表す。
実測では [リンク](../2026-12-30-map-and-text/link.sh)の際に `MIMALLOC` で
`libmimalloc-f291bfb0a7413c49.rlib` のパスを指定した。

WSL2 Linux x86-64、Core i7-12700 の論理 CPU 6、rustc 1.100.1、Python 3.14.4、
Node 26.14.0。ほかのビルドも並行していた。[実行器](../2026-12-30-map-and-text/driver.rs)
は `RunInput` が選択したプログラムで新しい VM を起動し、データの構築から出力バッファへ
結果を書き込むまでを測る。起動、ソースの読み込み、型検査、レジスタ命令への変換は含めない。
ディスクキャッシュを無効にし、実行中の機械語生成は含めた。

1. [補助関数の例](../2026-12-31-callback-boundaries/measure.py)は 1 回予熱、5 回測定。
   各回で先行する版を入れ替えた。[各実行](pairs.csv)の `round` が 0 の行が予熱である。
2. [日常例](../2026-12-31-recursive-code/measure.py)は 4 回ずつ交互に実行し、
   16 回の予熱後、16 回の中央値を 6 個取り、その中央値を使う。[組ごとの記録](daily.csv)の
   `group` が −1 の行が予熱である。
3. 各組の入力を新旧 2 プロセスで実行し、プロセスを起動し直して計 3 セッション実施した。集計では各版の中央値とその比、
   セッションごとの比の範囲を区別した。`first` は初回の実時間、`cpu` はプロセス CPU 時間の倍率を表す。
4. [Python](peers.py) と [Node](peers.cjs) は日常例と同じ 16 回予熱、16 回ずつ 6 組、
   3 セッションで、毎回結果を照合し[時間](peers.csv)を記録した。計時には出力を含めない。
   木は両言語とも以前の木を直接変更せず、更新経路の親を作り直す。
   口座は Python の名前付きタプルと Node のオブジェクトを使い、更新するたびに 2 件を作り直す。
   リストの追加には `append` と `push` を使う。Yuami では `+` を使い、以前のリストへの
   参照が残っていないことを実行系でも確認する。予熱回数や表現の違いがあり、別言語の数値は目安とする。

## 予備調査

前回の計測用ライブラリ `ae2a131264` を新しい実行器にリンクし、`bst` 500 回、`bank` 4,500 回、
`evaltree` と `gen` 各 9,000 回を別プロセスで実行した。`perf record --no-buildid -e cpu-clock:u -F 999` と
`perf report --no-children -n --stdio --sort symbol` を用いた。[標本の内訳](profile.tsv)には
各 1% 以上のシンボルを残した。起動や変換も含む。23,000 個の答えが日常例の期待値と一致した。
木の挿入では `Machine::enter` 22.64%、分岐の `choose` 7.24%、`constructor` 4.06%。
口座更新では整数レコード向けの `portable::run` が 71.26% であり、呼び出しの変更による
大きな短縮は見込んでいない。

入力フォルダ `control` 内で、旧計測版をリンクした実行器に名前、指定回数の `run`、
`end` を各 1 行で送った。例として `bst` の採取は次のように再現できる。
`DRIVER` は実行器の絶対パスを指定する。

```bash
export YUAMI_CACHE=off YULANG_CACHE=off
{ echo bst; for ((i=0;i<500;i++)); do echo run; done; echo end; } |
    taskset -c 6 perf record --no-buildid -e cpu-clock:u -F 999 -o bst.perf -- "$DRIVER" >bst.out
perf report --no-children -n --stdio --sort symbol -i bst.perf >bst.sums
```

## 回帰の検査

- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --lib -- cps::program::compile::consume::tests cps::program::machine::rebuild::tests cps::program::machine::comparison::tests cps::program::image::tests`
  で 24 件が通った。読まれる順序、再帰の深さ、親を共有したままの更新、効果を伴う枝、
  実行用のイメージを読み直した後の再構築を含む。
- `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind --test cli_cps -- --test-threads=2`
  で各 694、18、30、11、83 件が通った。[追加した 5 件](../../../crates/yu-core/tests/cps_runtime/control/windows.rs)
  は複数の実引数が同じ値を参照する場合、以前の値の捕捉、継続を 2 回使った場合のリストの内容、
  許可の開いた関数引数と捕捉側の効果、複数の書き方でのコピー数を検査する。
- JIT を含むデバッグ版 CLI で[継続の照合](../2026-12-18-resumptions/run.py)を
  `--jobs 2` で実行し、592 組が一致した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例 24 本が通った。
  [CallOperands.snapshot](../../../lean/Yulang/CallOperands.lean) が依存する公理は
  `propext` と `Quot.sound`。局所読み取りの列と保持する位置を与えたときの読み取り結果を扱う。
  Rust で読み取り列を取り出す処理、分岐の判定表、レジスタ VM 全体の証明は含まない。
- `cargo test --offline --locked -p yu-core --features syntax,pdf --test cps_runtime -- --test-threads=2`
  で JIT を含めない場合も 688 件が通った。
- 補助関数などの 17 本は [Script、通常 VM、観測 VM](../2026-12-30-indexed-sums/check.rs)を照合した。
  [コピーの観測](probe.rs)に使う観測 VM と `evaluate_ssa` の結果を比較し、新旧の
  [全出力](outputs.tsv)が一致した。さらに[深さの上限](../2026-12-30-everyday-integration/depth.rs)を
  0–9、12、16 に変えると各版で 187 件が成功し、上限 0 の 17 件が `Depth` になった。
  全 204 件で通常 VM と観測 VM、新旧の間で差はなかった。
- 最初の比較は全例がレジスタ実行で、予熱を含めて補助関数などの 612 回と日常例の 10,752 回が
  すべて期待値に一致した。[追試](alternate.py)は 2 プロセスで 4 本の実行順を
  毎回入れ替えて 16 回の予熱、16 回ずつ 16 組の測定を行い、2,176 回の結果を照合した。
  [各組の記録](alternate.csv)は `group` が −1 の行が予熱である。`old_ms` と `new_ms` は
  各版の中央値、`q1`、`median`、`q3` はペア内の倍率の中央値を各組から集めた四分位数。
- [予備調査・別言語・比較・追試の実時間](meter.tsv)は計 24 プロセス、41.96 秒。
  時間にはドライバの起動や予熱も含む。ビルドと別途行う正しさの検査は計時していない。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked -j2` が通った。
  組版の `Priced` と `letter` には既存の未使用警告がある。
  リリース版の計測後に組版の変更 `ae21bd64e4` を取り込んだ。取り込み後も上記 3 つと
  `cargo test --offline --locked -p yu-core --features syntax,pdf,jit --test cps_runtime -- --test-threads=2`
  の 694 件が通った。実行系と Lean の対象ソースが取り込み前と同一であることを確認した。
  計測全体は再実行していない。再現用スクリプトは構文、ソースの再構成、入力の一致、
  CSV からの再集計を検査した。Wasm での実行とワークスペース全体のテストは今回の対象外。
