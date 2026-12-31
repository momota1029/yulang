# 計測と検証の手順

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#同じ辞書を繰り返し読む畳み込み)

## 再現

ルートで空いている論理 CPU と未使用の出力ディレクトリを指定する。

```bash
bash notes/verification/2026-12-31-map-lookups/replay.sh /tmp/yuami-lookup 6
```

[スクリプト](replay.sh)は旧版 `399d9c2ca5` と新版 `8884289c23` を取り出し、
実行後に途中のソースとバイナリを削除する。`YUAMI_STAGE=direct` を付けると
旧版と、各キーで毎回木をたどる中間版 `8d1c2dd5af` を比較できる。
`YUAMI_STAGE=ab` は中間版と新版の対照。計測器の `base` と `jit` は順に各実験の
変更前と変更後を指す。どれも JIT を有効にしてビルドしたレジスタ VM である。

- WSL2 Linux x86-64、Core i7-12700 論理 CPU 6、Rust 1.100.1、Python 3.14.4、
  OCaml 4.14.2、Valgrind 3.26.0。ビルドが別途並行していた。
  `cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
  実測では依存を再利用し、各版で yu-core をクリーンビルドした。リンク時に
  `MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を指定した。
- [入力](prepare.py)は [元の例](../2026-12-30-map-and-text/samples/probe.yu) から生成した。
  1,021 個の組を作り、順に挿入する。検索は 16,384 回、代表例では
  `(i * 421) mod 1531` を探す。命中 10,923 回、値の総和 5,583,605。
  `setup` は挿入まで同一で件数だけを出力する。検索込みと構築だけでは出力と解放対象も
  変わるため、差は概算に限る。整数列と文字列の例では検索キーの列を作る時間も含める。
  全実行の結果を Python の辞書で独立に計算した期待値と照合した。
- [Yuami の計測](lookups.py)は[共通の計測器](../2026-12-30-map-and-text/paired.py)と
  [ドライバ](../2026-12-30-map-and-text/driver.rs)を使う。ディスクキャッシュは無効。
  起動、読み込み、型検査、レジスタ命令への変換を除く。反復ごとに VM を作り、
  データ作成からバッファへの出力と VM の解放までを含む。動的な機械語生成があれば含む。
  4 回ずつ交互に実行し順を反転。16 回の予熱後、16 回ずつ 6 組の中央値を取り、
  組の中央値をセッションの値とする。新しいプロセスで 3 セッション測定し、その中央値を載せる。
  各セッションの倍率の最小・最大も併記する。
- [OCaml](peer.ml) の標準の `Map.Make(Int)` に同じ順で挿入し、同じキーの列を引く。
  内部表現と平衡条件は異なる。構築のみの例で OCaml の `cardinal` は木を走査する。
  どちらも結果を検算し、OCaml の表示は計時に含めない。[実行](peer.sh)と[集計](peer.py)は
  同じ CPU、反復数、中央値を使う。OCaml は別プロセスで、Yuami との交互実行は行っていない。
- [メモリ計測](../2026-12-31-node-storage/alloc.rs)はシステムアロケータを使う別実行で、
  16 回の予熱後の 1 回における要求回数、要求量、保持量のピークを数えた。
  再確保も 1 回に数え、出力を破棄した後の差分も調べた。プロセス全体の RSS とは異なる。
  [命令数](count.sh)は Callgrind の呼び出し先を含む値を[抽出](instructions.py)した。
  `execute` は通常の VM 2 回分で、他の列には内訳が重複する。独立したシンボルが
  残らなかった場合も `-` とする。
- 日常例 16 本には[従来の計測器](../2026-12-31-recursive-code/measure.py)を使った。
  [各組](daily.csv)には予熱の組も記録する。[集計](daily.txt)の倍率は旧版÷新版で、
  辞書 16 本の集計に載せる新版÷旧版の逆向きである。

## 正しさ

[通常版と縮小版](answers.tsv)の各 16 本と[追加の 3 本](guard.tsv)で、Script、
通常のレジスタ実行、観測用実行を[比較](../2026-12-30-indexed-sums/check.rs)した。
追加例は[同じ場所に入る異なるキーと新旧の辞書](guard/rebind.yu)、
[長さの異なる文字列](guard/unicode.yu)、[最後の未使用の除算](guard/late.yu)。
縮小版は 17 件の辞書と 73 回の検索を使い、[12 段階の深さ](../2026-12-30-everyday-integration/depth.rs)
で[通常と観測時の出力またはエラー](depth.tsv)も照合した。

[Lookup.lean](Lookup.lean) 冒頭のコマンドで `Yulang.OrderedTree` を読み、
`--trust=0` で検査した。`#print axioms` は `Memo.empty` に依存なし、
`selected`、`Memo.get_spec`、`publish` に `propext` のみ。
純粋で比較が一致する場合の探索、表の不変条件、枝が通常の呼び出しと一致する場合の
畳み込みを扱う。Rust での比較関数の判定、深さ、レジスタ命令の変換との対応は仮定に残る。

## 交互比較と計測枠

OCaml 単独では初回の[各回](direct/peer.csv)・[集計](direct/peer.txt)と
2 回目の[各回](peer.csv)・[集計](peer.txt)で代表例が 0.808 → 1.427 ms と変動した。
旧版と中間版の[各組](direct/lookups.csv)・[集計](direct/lookups.txt)や
他の時間帯の絶対値とは直接比較しない。言語間の判断には
[交互比較](cross.py)と [OCaml の入出力](serve.ml)を使った。同じ OCaml の
構築・集計を測り、表示は計時の後に行う。3 処理系を一組の中で順に 4 回ずつ実行し、
その順と逆順を 2 回ずつ使う。先頭の処理系を組ごとに交替し、全結果を照合した。
`cross.csv` の group -1 は予熱である。表の中央値と範囲は 3 セッションの値から求め、
倍率は各セッションで計算してから中央値を取った。

メモリ計測の最初の 12 本に次いで 4 本を追加した際、`sparse` のキー変換が
検索側だけに適用されていた。独立の期待値との差で判明し、入力生成を直し 16 本とも取り直した。
採用するメモリ計測とすべての時間比較は修正後の入力で行った。
[実測の計測枠](meter.tsv)は計 56 プロセス、199.69 秒。
確保 5、命令数 12、OCaml 単独 6、2 版の比較 3 組と日常例で計 24、
3 処理系の交互比較で 9。複数プロセスを束ねた測定器はその経過時間を数える。
コンパイルと計時しない検算を除く。再現用スクリプトは指定した 2 版だけを比較する。

## 実装の検査

```bash
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- \
  'machine::rebuild::' 'machine::ordered::' 'machine::walk::' 'program::value::node::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- \
  'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast \
  --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
```

順に 46 件、278 件、705 + 11 + 18 + 30 件が成功し、整形、依存関係、ワークスペースの
検査も成功。計測に使用した新版の release ライブラリにも
[統合テスト](../2026-12-31-jit-creation/release.sh)を接続し、705 件が成功した。
全ワークスペースのテスト、Wasm での実行、Lean 全体のビルドは対象外。
