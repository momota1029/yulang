# 計測と検査

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#整数の組を繰り返し走査する)

## 再現

履歴を含むチェックアウトのルートから、未使用の出力先と空いている論理 CPU を指定する。
計測器は Linux 用で、Python 3、OCaml のネイティブコンパイラと Rust を使う。

```bash
bash notes/verification/2026-12-31-pair-traversals/replay.sh /tmp/yuami-pair-final 6
YUAMI_STAGE=consumers bash notes/verification/2026-12-31-pair-traversals/replay.sh /tmp/yuami-pair-consumers 6
```

[再現スクリプト](replay.sh)は旧版 `a984163426` の `script/cps` に計測した Git の木を重ねる。
中間版は `d203dc4d7f`、範囲から組を生成する部分と for の分解も処理する新版は
`6a37748f75`。実測では旧版のバイナリを両比較で共用した。計測器の `base` と
`jit` は変更前後を表す。どちらも JIT を有効にした。

- WSL2 Linux x86-64、Core i7-12700 論理 CPU 6 固定。Rust 1.100.1、Python 3.14.4、
  OCaml 4.14.2。ほかのビルドが並行していた。
  `cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
  依存を再利用し yu-core を各版でクリーンビルドした。時刻を取るバイナリには
  `libmimalloc-f291bfb0a7413c49.rlib` をリンクした。
- [入力](prepare.py)は 4,096 組で、各行が `((i*233) mod 1021, i+1)`。
  [比較](compare.py)では 3 実装を別プロセスで起動し、同じ CPU で 4 回ずつ交互に実行する。
  順序を反転し、最初に走る処理系も入れ替える。16 回の予熱後に 16 回ずつ 6 組。
  組内の中央値、組間の中央値の順に取り、新しいプロセスで繰り返した 3 セッションの
  中央値と範囲を示す。倍率はセッションごとに計算する。毎回 Python で求めた答えと照合する。
  [集計前の値](compare.csv)は各組の中央値（ns）。予熱を行う組は `group=-1` で、
  各入力の初回実行も記録する。同じプロセスの先行入力が生成した機械語は残りうる。
- [Yuami](../2026-12-30-map-and-text/driver.rs)はキャッシュを無効にして起動、読み込み、
  型検査とレジスタ命令への変換を計時から除く。入力の列は毎回作る。新しい VM の作成、
  実行中の機械語生成、答えのバッファへの出力と VM の解放を含む。
  [OCaml](peer.ml) は `ocamlopt -I +unix unix.cmxa peer.ml -o run-ocaml`。
  毎回 List.init で組の連結リストを作り、List.map や List.fold_left で処理する。
  Unix.gettimeofday を使い、出力の文字列化を除く。整数はすべて即値の範囲に収まる。
  slice は先頭と末尾を落とすたびに OCaml で残るリストの背骨を複製する。
- [メモリ計測](../2026-12-31-node-storage/alloc.rs)は実時間とは別にシステムアロケータで
  16 回予熱後の 1 回を数える。要求には再確保を含む。ピークは計測開始時からの生存バイト増分。
  以前からある機械語、スタック、メモリマップなどは含まない。
- [追加の 6 本](paths.py)は 4,096 組の `(i,i+1)` を使う。添字は `(i*73) mod 4096`。
  効果には送信値とそれまでの再開回数の和を返す。打ち切りは 2,049 件目の要求で起きる。
  [辞書の 12 本](../2026-12-31-map-construction/prepare.py)と同じ
  [計測器](../2026-12-30-map-and-text/paired.py)で 2 実装を比較する。
  [日常例 16 本](../2026-12-31-recursive-code/measure.py)も同じ回数で、
  型検査済みの入力を再利用する。辞書と追加の 6 本の集計は新版÷旧版、
  日常例の集計は旧版÷新版。

## 正しさ

[標準の 12 本と 17 組の縮小版](answers.tsv)で、旧版・中間版・新版の Script、
通常のレジスタ実行と観測用実行の[出力を比較](../2026-12-30-indexed-sums/check.rs)した。
[追加の 6 本](extra.tsv)は旧版と新版の 3 経路を比較した。
新版の標準と縮小版は[深さの上限を 12 通りに変え](../2026-12-30-everyday-integration/depth.rs)、
[通常と観測時の結果](depth.tsv)をエラーも含めて照合した。

[Consumers.lean](Consumers.lean) の 4 補題を次のコマンドで検査した。
`#print axioms` は completed と fold が propext、declined と map が propext と Quot.sound。
各ステップの検査成功時に、対応する呼び出しが展開した値を純粋に返すという仮定を置く。
効果の再開と打ち切り、Rust の検査との対応や機械語のメモリ操作は対象外。

```bash
(cd lean && lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-31-pair-traversals/Consumers.lean)
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- 'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- 'machine::rebuild::' 'machine::ordered::' 'machine::walk::' 'program::value::node::' 'value::packed::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --test cps_runtime -- ssa::pairs:: --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
```

JIT 有効時の単体テスト 285 件、実行系 717 件と関連の 11、18、30 件、JIT 無効時の
単体テスト 53 件と [組のテスト](../../../crates/yu-core/tests/cps_runtime/ssa/pairs.rs)
10 件が通った。計測した release ライブラリに[直接リンク](../2026-12-31-jit-creation/release.sh)
した実行系 717 件も通った。全機能のテストや Lean プロジェクト全体の検査は実行していない。

## 追加比較と計測枠

[追加の比較](controls.sh)は OCaml の List.init、List.map、List.fold_left を Array の
同名の関数に替え、両端を落とす操作には Array.sub を使う。配列の要素は整数の組。
Yuami 旧版と新版も同時に測り直した。辞書の literal と probe は別の組で再検査した。
[反復数](steps.tsv)は[別の実行](steps.rs)で、16 回予熱後の 1 回を観測した値。
時刻を取る実行にはこの集計を加えていない。

[中間版](consumers/meter.tsv)と[新版](meter.tsv)を合わせて計時対象 66 プロセス、55.67 秒。
compare は各 9、arrays は 9、dict と daily は各 6、paths と recheck は各 6、
割り当ては 3 版各 1。コンパイルと計時しない照合は別。再現スクリプトで両段階を
別々に実行すると旧版の割り当ても 2 回測る。
