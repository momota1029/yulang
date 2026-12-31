# 計測と検証の手順

[結果](README.md)・[計画](plan.md)・[設計](../../design/2026-12-30-continuation-arguments.md#整数の組を生成して辞書に入れる)

## 再現

リポジトリのルートで、空いている論理 CPU と未使用の出力ディレクトリを指定する。

```bash
bash notes/verification/2026-12-31-map-construction/replay.sh /tmp/yuami-construct 6
```

[スクリプト](replay.sh)では削除の修正後の `4662165dba` を旧版とする。
並行する組版の変更を混ぜずに再現するため、同じソースの `script/cps` に
それぞれ計測した Git の木を重ねる。組の列は `c8cdfd8939`、作業中の木も変えた版は
`3e49272c5e`、添字の修正を加えた新版は `a40a42528e`。
どの版もこの範囲の外のライブラリと実装は旧版と同一。
`YUAMI_STAGE=pairs` または `YUAMI_STAGE=compact` で旧版と各中間版を比較できる。
`YUAMI_STAGE=ab` は両中間版の直接比較。
Callgrind は `pairs` と `compact` だけで実行し、読み出し 2 本の実時間は既定の `final` で測る。
旧版と各段階の Git オブジェクトが必要なため、履歴を含むチェックアウトを使う。
計測器の `base` と `jit` は各比較の変更前と変更後を表し、両方とも JIT を有効にした。

- WSL2 Linux x86-64、Core i7-12700 論理 CPU 6、Rust 1.100.1、Python 3.14.4、
  OCaml 4.14.2、Valgrind 3.26.0。別のビルドが並行していた。
  `cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
  実測は依存を再利用し各版で yu-core をクリーンビルドした。実時間の計測には
  `libmimalloc-f291bfb0a7413c49.rlib` をリンクした。
- [入力生成](prepare.py)は[検索](../2026-12-30-map-and-text/samples/probe.yu)と
  [構築後の集計](../2026-12-30-map-and-text/samples/create.yu)を基に、1,021 件の
  入力と独立に計算した期待値を生成する。代表例のキーは `(i * 233) mod 1021`、
  値は `i + 1`。検索は `(i * 421) mod 1531` で 16,384 回。
  10,923 件が命中し値の総和は 5,583,605。各実行で答えを照合した。
- [Yuami の比較](compare.py)には[共通の計測器](../2026-12-30-map-and-text/paired.py)と
  [ドライバ](../2026-12-30-map-and-text/driver.rs)を使う。キャッシュを無効にし、起動、
  読み込み、型検査、レジスタ命令への変換を除く。反復ごとに VM を作り、入力の生成、
  実行時の機械語生成があればその時間、バッファへの出力、VM の解放を含める。
  4 回ずつ交互に実行し順を反転。16 回の予熱後、16 回ずつ 6 組の中央値を取り、
  組の中央値をセッションの値とする。新しいプロセスで 3 セッション測定し、
  その中央値とセッションごとの倍率の範囲を載せる。
- [OCaml の Map.Make(Int)](../2026-12-31-map-lookups/peer.ml) と
  [入出力](../2026-12-31-map-lookups/serve.ml)を組み合わせ、
  [3 者を交互に計測](../2026-12-31-map-lookups/cross.py)した。同じ順で組の列を
  作り挿入し、同じキーを検索する。平衡条件と表現は異なり、OCaml の `cardinal` は
  木を走査する。OCaml の表示は計時に含めない。
- [メモリ計測](../2026-12-31-node-storage/alloc.rs)にはシステムアロケータを使い、
  16 回予熱後の 1 回で再確保を含む要求回数、要求量と保持量のピークを数えた。
  これはプロセス全体の RSS とは異なる。[Callgrind](count.sh) の呼び出し先を含む
  命令数を[抽出](instructions.py)した。`execute` は新たな VM 2 回分。
  各内訳は重なり、独立したシンボルが残らない場合も `-` とした。
- 日常例 16 本は[従来の計測器](../2026-12-31-recursive-code/measure.py)で比較した。
  [各組](daily.csv)には予熱も記録する。[集計](daily.txt)の倍率は旧版÷新版で、
  [辞書の集計](construct.txt)の新版÷旧版と向きが逆である。

## 正しさ

[通常版と縮小版](answers.tsv)の各 12 本と[追加の 5 本](guard.tsv)で、旧版・二つの中間版・新版の
Script、通常のレジスタ実行、観測用実行を[比較](../2026-12-30-indexed-sums/check.rs)した。
最後の[未使用の除算](guard/late.yu)と[桁あふれ](guard/overflow.yu)、
[項の入れ替え](guard/swap.yu)、[二重の切り出しと以前の木の保持](guard/window.yu)
に加え、[2,048 回の挿入・削除・置換](guard/mixed.yu)で毎回の件数を集計した。
縮小版は 17 件の辞書と 73 回の検索を使い、新版では
[深さを 12 通りに変えて](../2026-12-30-everyday-integration/depth.rs)
[通常と観測時の結果](depth.tsv)も照合した。
[読み出しの 2 本](read.tsv)は旧版と新版の 3 経路を照合した。

[Pairs.lean](Pairs.lean) 冒頭のコマンドで `--trust=0` による検査を行った。
`#print axioms` は `produced` と `publish` の両方で `propext` と `Quot.sound`。
各項の検査が成功すれば同じ組を純粋に返すとの仮定を置く。
Rust の検査、格納形式や AVL 木の更新との対応は対象外。
既存の [RegisterCalls.lean](../../../lean/Yulang/RegisterCalls.lean) の写しに
`#print axioms Yulang.RegisterCalls.tuple_window` を加え、`lean/` から
`lake env lean --trust=0 -DwarningAsError=true` で検査した。この補題は公理に依存しない。

## 検査コマンド

```bash
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- \
  'cps::program::machine::' 'cps::program::value::' --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast \
  --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2
cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- \
  'machine::rebuild::' 'machine::ordered::' 'machine::walk::' 'program::value::node::' 'value::packed::' --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --offline --locked -j2
```

組版の変更を取り込んだ `6e5d019357` 上の実装で、順に 285 件、705 + 11 + 18 + 30 件、
53 件が成功した。整形、依存関係、ワークスペースの検査も成功し、組版側の
`Priced` と `letter` が未使用という警告が残った。
計測に使用した新版の release ライブラリにも
[統合テスト](../2026-12-31-jit-creation/release.sh)を接続し、705 件が成功した。
全ワークスペースのテスト、Wasm 実行、Lean 全体のビルドは対象外。

## 計測枠

[消費記録](meter.tsv)は段階、処理、秒数、終了コードの順。実測は 96 プロセス、127.10 秒。
`construct`・`daily`・`ab`・`read` は各 6、`cross` は各 9、`recheck` は 3、
他は各 1 プロセス。コンパイルと計時しない正しさの検査は別。
`preliminary` は削除の修正前の調査で、長さの取得を直す前に失敗した計測を含む。
実測では旧版を使い回した。各段階を個別に再現すると、旧版を重複して測る。

`YUAMI_STAGE=recheck` で[追加の比較](recheck.py)だけを行える。
入力は `indexed`、`literal`、`log`。旧版・第二段階・新版を 4 回ずつ交互に実行し、
1 セッションの 6 組で組ごとの倍率の中央値と範囲を求める。
