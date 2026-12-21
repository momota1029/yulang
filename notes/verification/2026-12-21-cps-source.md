# 同じ Yulang ソースで選択的 CPS と Script を比較する

2026-12-21、[継続の試作](../../tools/continuations/cps/README.md)の検証記録。
標準のフロントエンドで検査を通った四本を、それぞれ同じソースから二通りに実行した。
今回の判断は、通常の値引数と二項演算を共通の復帰フレームで扱う方式を研究版に採用すること。
通常の `yulang` は従来の経路を使う。

## 何を変えたか

[ソース変換](../../crates/yu-core/src/effect/nominal/syntax/script/cps.rs)は
`cps-experiment` feature で有効になる。通常の構文解析と検査を一度行い、
同じ構文木を追加で一度たどって束縛を相対位置に変換する。演算子の結合には
標準の条件式の分解を使う。同じ親の別の操作も、別の親の同名の操作も区別する。
末尾の `say` 群を順に評価し、スカラーの出力列を受け取る。

[評価順の規定](../../spec/03-expressions.md)に従い、関数の値を得てから引数を評価する。
当初の変換は通常の呼出しを二つの厳格な let で表し、算術を外部変数に置いた関数への
数対の受渡しで実装した。初回の `payload` は Script が 921.6 ns［837.5–952.3］、
試作が 1238.1 ns［1233.2–1502.2］で、呼出しをこの形で残すと不利だった。

[変換器](../../tools/continuations/cps/lower.rs)が現在作る復帰先は、
左の値と、右の値が返ったときに行う処理を保持する。右が直接評価できればその場で処理し、
中断し得る場合だけフレームを積む。演算用の中間の数対と呼出しごとの二つの環境拡張を省いた。
通常の仮引数は既に値であると解析できる。元のバイトコード用の遅延引数はそのまま扱う。
この変更で `escape` の式のグラフは 67 セルから 39 セルになった。

## 保護を外す位置

[ハンドラの衛生性](../../spec/05-effects.md)の検査用に、
[内側で再開する例](../../tools/continuations/cps/examples/protected.yu)と
[外に持ち出した継続を再開する例](../../tools/continuations/cps/examples/escape.yu)を使った。
前者で `h` の要求を内側の `k2` が横取りする差を見つけた。

1. 関数や継続を通常の引数として渡すとき、呼出しごとに番号を発行する。
   呼出しのフレームと引数の値に同じ番号を残し、その値を呼んだ位置に保護境界を置く。
2. [探索](../../tools/continuations/cps/evidence.rs)は内側から外側へ進む。
   保護境界に出会うと位置を記録し、一番近い候補をいったん残す。
   対応する呼出しに到達したら、その区間にある候補を取り消す。
   その時点までに通った他の候補もすべて同じ区間内にある。
3. 継続の外にあった呼出しが既に戻っている場合、対応するフレームが無いので
   その境界による取消しは起きない。再開先のハンドラを選べる。

探索対象のフレーム数を D、未決の保護番号の最大数を H とすると、
追加の番号表に対する操作は全体で O(D log(H + 2))、補助領域は O(H)。
保護境界が無ければ番号表のヒープ割当ては無い。明示的な効果行、再帰やデータ内の
高階値を含む一般の衛生性との対応は未検証。

## 変換済みのプログラム一回あたりの時間

最終版の中央値と範囲。単位は ns。倍率は Script の中央値を試作の中央値で割った値。

| ソース | 出力 | セル数 | Script | 選択的 CPS と adaptive | 倍率 |
| --- | --- | ---: | ---: | ---: | ---: |
| [escape](../../tools/continuations/cps/examples/escape.yu) | 701、802 | 39 | 2950.9［2924.8–2971.9］ | 1549.5［1515.8–1566.2］ | 1.90 |
| [multishot](../../tools/continuations/cps/examples/multishot.yu) | 27 | 17 | 1049.3［1047.8–1073.8］ | 527.8［521.8–550.3］ | 1.99 |
| [protected](../../tools/continuations/cps/examples/protected.yu) | 501 | 32 | 1821.9［1749.7–1996.9］ | 1022.2［996.2–1036.2］ | 1.78 |
| [payload](../../tools/continuations/cps/examples/payload.yu) | 12 | 23 | 901.5［880.4–949.7］ | 526.7［525.8–550.8］ | 1.71 |

[計測器](../../tools/continuations/cps/source.rs)は同じプロセスの中で
`Script::run_with_host` の `Host::Preview` と変換済みの `Code::run` を交互に先行させた。
一回の暖機と三回の計測を各 2,000 実行ずつ行い、毎回、期待した出力バイト列と照合した。
実行状態の準備、出力バッファ、結果の破棄、試作のカウンタを含む。
起動、解析、推論、変換、端末への書き込みとメモリのピークは測っていない。
四本とも短く、標準側には汎用の実行環境を準備する費用も含まれる。
継続単体への寄与、長い処理や CLI 全体への効果はこの表からは決められない。

最初の変更後の計測は Lean 監査と重なり、`escape` の Script が
3940.9 ns［3275.5–5828.5］と振れた。監査とビルド終了後の再検査では
2727.7 ns［2719.8–2743.3］対 1508.0 ns［1476.3–1544.0］だった。
真偽値の等値判定を追加した後の計測を上表に採った。
元の [Term 同士の比較](2026-12-21-continuation-slices.md)も全 14 条件で結果照合を通した。
計測は変更前後の二種類ずつとソースの追加二回で合計 6 プロセス、ビルド込み約 38 秒。

## 再現と検査

取り込み先の基点は `4ff3bfe6e9`。WSL2 Linux 6.18.58.1、Core i7-12700、
論理 CPU 3、rustc 1.100.1、`yu-core` は release、試作は `rustc -O`。

```sh
tools/continuations/cps/run.sh test
tools/continuations/cps/run.sh run tools/continuations/cps/examples/escape.yu
taskset -c 3 timeout 90 tools/continuations/cps/run.sh source-bench
taskset -c 3 timeout 90 tools/continuations/cps/run.sh bench
cargo test --config profile.test.package.yu-syntax.opt-level=1 --offline --locked -p yu-core \
  --features cps-experiment --test script_handler_state --test script_resumed_hygiene \
  --test script_escape -- --test-threads=2
```

- 試作は 45 件。ソースの成功例を全 CPS と選択的 CPS、それぞれ七つの探索・再開方式で比較した。
  `escape` は捕捉三回と再開四回も検査した。長さ六の並び 15,625 通りで、
  保護区間を個別に塗ってから選ぶ参照手順と候補を一つ保持する手順が一致した。
- 既存の回帰検査は合計 61 件。標準の未処理要求と、検査が通る文字列出力の範囲外診断を区別し、
  実行コマンドがどちらも標準出力を空のまま失敗することを確認した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  試作の rustfmt 検査を実行した。
- [SourceCalls](../../lean/Yulang/SourceCalls.lean) の補題は名前の解決、左右の評価と受渡し、
  一区間の候補の除去を扱う。`lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  Lean CI の実行例 24 件を通した。ソース変換全体、実行中の番号の対応や Rust との等価性は未証明。

次は捕捉した継続を別の高階関数へ渡す例を増やし、複数の動的な保護区間をまたぐ探索を
仕様上の可視性と直接照合する。既定の実行系への採用は、その検証と変換時間を含めた比較の後に判断する。
