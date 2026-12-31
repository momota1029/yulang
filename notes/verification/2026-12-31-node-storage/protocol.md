# 再現と確認範囲

[結果](README.md)・[採用条件](plan.md)・[実装の設計](../../design/2026-12-30-continuation-arguments.md#列挙値の位置引数と共有)

リポジトリのルートで、未使用の出力先と空いている論理 CPU を指定する。
[再現スクリプト](replay.sh)は比較用のソースとビルド先を一時領域に用意し、終了時に削除する。

```bash
bash notes/verification/2026-12-31-node-storage/replay.sh /tmp/yuami-node-storage 6
```

## 計測条件

- WSL2 Linux x86-64、Core i7-12700 の CPU 6。並行して他のビルドも走っていた。
  rustc 1.100.1、Python 3.14.4、Node 26.14.0、OCaml 4.14.2、Valgrind 3.26.0。
- `base` は `d1943a8d43`、`jit` はその版に今回のレジスタ VM と命令化の変更だけを適用したもの。
  どちらも `cargo build --release --locked -p yu-core -j4 --features syntax,pdf,jit --lib`。
  依存先を再利用し、各版で yu-core をクリーンビルドした。ディスクキャッシュは無効。
  [計時](../2026-12-30-map-and-text/driver.rs)では mimalloc を使い、実測は
  `MIMALLOC` で `libmimalloc-f291bfb0a7413c49.rlib` を選択した。
  プロセスの起動、構文解析、型検査、命令化は時間に含めない。
  反復ごとに新しい VM を作り、入力データの構築、実行中の機械語生成、結果の出力バッファへの
  書き込み、木の解放を含めた。組版やコンパイルの性能を示す数字ではない。
- [前回と共通の 14 入力](../2026-12-31-tree-updates/protocol.md)と、
  [左右の走査、捕捉、連結リスト、葉の集計、式の木](../2026-12-31-tree-folds/trees.py)に
  [部分一致](extra/partial.yu)と[派生した等値比較](extra/equal.yu)を加えた。
  [22 本の時間](trees.csv)と[日常例 16 本](daily.csv)は、各セッションで新旧 2 プロセスを
  立ち上げ、4 回ずつ交互に実行した。16 回の予熱後に 16 回ずつ 6 組を測り、
  組の中央値の中央値をセッションの値とした。3 セッションの中央値とセッション内の比の範囲を示す。
  各回で期待値を照合した。[22 本の集計](trees.txt)は新÷旧、
  [日常例の集計](daily.txt)は旧÷新。日常例のみ予熱の組も記録した。
- [Python と Node](peers.csv)は同じ 2,000 件を順に挿入し、更新経路の親を作り直す。
  [OCaml](ordered.csv)では同じ木と標準の `Map.Make` を使う。辞書は内部表現が異なる。
  各言語とも出力を除き、反復数は Yuami と同じ。期待値は毎回照合した。
  [Python と Node の集計](peers.txt)・[OCaml の集計](ordered.txt)を参照。
- [メモリ確保の計数器](alloc.rs)は Rust の System アロケータを使う別プロセスである。
  観測実行で出力を得て通常実行で 16 回予熱し、その後の 1 回だけを数えた。
  `requests` は成功した確保と再確保の合計。再確保では変更後の要求サイズ全体を
  `bytes` に加算し、同時に保持する量には新旧の差を加える。`peak` は開始時からの
  増分の最大値。`live` は結果のバッファを含み、`after_drop` はその解放後の値。
  予熱時のキャッシュとの入れ替えがあり得る。確保の管理領域、スタック、直接のメモリマップは
  対象外であり、プロセスの RSS やリークの測定には使わない。
  [旧版](storage-base.tsv)・[新版](storage-jit.tsv)を参照。
- [命令数](instructions.tsv)は [Callgrind](../2026-12-31-tree-updates/count.sh) で測った。
  起動と命令化を除いた通常 VM 2 回分の合計を `execute` に記録した。
  内訳は呼び出し先を含むため合算しない。`-` には独立したシンボルがない場合を含む。

## 計測した四つの段階

初案の [確保](storage-initial.tsv)、[木の各回](initial-trees.csv)・[集計](initial-trees.txt)、
[日常例の各回](initial-daily.csv)・[集計](initial-daily.txt)も保存した。
中間案も [確保](intermediate/storage-jit.tsv)、[木](intermediate/trees.txt)、
[日常例](intermediate/daily.txt)と[追試](intermediate/recheck.txt)を保存した。
行の分割を遅らせた最初の実装の [日常例](split/daily.txt)、
[追試](split/recheck.txt)、[命令数](split/offpath.tsv)も参照。

`YUAMI_STAGE` を設定し、同じスクリプトを別の出力先で実行する。
各版とも `aa535110f4` 以降の `crates/yu-core/src` の差分だけを比較元に適用した。

| YUAMI_STAGE | 差分の終点 | 前段階からの変更 |
| --- | --- | --- |
| `initial` | `89ed4f8ff7` | 節の格納、分解と更新 |
| `intermediate` | `3c4b34a05a` | JIT の参照番号の共用、一項のみの取り出し |
| `split` | `ecc06f16be` | 必要な欄が決まってから `split_once` を繰り返す |
| `final`（既定） | `17700d1260` | 短い ASCII 行の直接走査 |

計測用の再構成ソースを 4 案とも実際のビルド入力と照合した。
各案の時間はその都度、交互実行した旧版と比べる。
実測は表の順で、旧版のバイナリ、旧版の確保計数、他言語の結果は共用した。
2 案目以降では命令数の調査と交互実行の追試を行い、旧版の命令数の記録を共用した。

[追試](../2026-12-31-tree-updates/recheck.py)では予熱 16 回に続いて 16 回ずつ
16 組を測った。1 回ごとに順序を反転し、組ごとに各ペアの旧÷新の中央値を求めた。
[各組の記録](recheck.csv)と[組間の四分位数](recheck.txt)を参照。
ログとナップサックの [命令数](offpath.tsv)も調べた。

計測した Yuami の実行回数は 4 案で、予熱込みで 22 本が 59,136 回、日常例が 43,008 回、
追試が 8,160 回。実時間の計測用ドライバは各回で出力を照合した。

[計測記録](meter.tsv)は実行用プロセス 97 個、経過時間の合計 169.88 秒。
確保計数 10、Python と Node 6、OCaml 3、木 24、日常例 24、追試 6、命令数 24。
交互実行では測定器全体の経過時間を数え、ビルドと計時しない検査は含めない。
同じ名前の行は上表の順で、命令数の旧版と確保計数の旧版はそれぞれ最初の計測だけを使った。

## 検証

- [通常実行と観測実行の照合](../2026-12-30-indexed-sums/check.rs)は 142 本。
  22 本の計測入力、[木の境界例](../2026-12-31-tree-folds/trees.py) 12 本、
  [挿入の変形例](../2026-12-31-tree-updates/variants.py) 54 本と
  [辞書の検査入力](../2026-12-30-map-and-text/prepare.py) 54 本を使った。
  [出力とエラー](answers.tsv) は Script、通常 VM、観測 VM と新旧で一致した。
  [深さの照合](../2026-12-30-everyday-integration/depth.rs)は挿入の変形例と
  辞書の 56 本で、深さ 0–9、12、16 を検査した。通常実行と観測実行で
  [成功 366 件と深さの上限に達した 306 件](depth.tsv)が一致した。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --lib -- cps::program::machine:: cps::program::value:: --test-threads=2`
  の 272 件が成功した。新旧の表現を混ぜた 32,768 段の解放、部分木と組の共有、
  弱参照の切り離し、親を置き換えたキャッシュの検査、再帰の各段で一項だけを選ぶ場合の
  読み出し 4 回と再生 4 回を含む。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf --lib -- machine::rebuild:: machine::ordered:: machine::lines:: machine::walk:: program::value::node:: --test-threads=2`
  は 50 件成功した。
- `cargo test --offline --locked -j2 -p yu-core --features syntax,pdf,jit --no-fail-fast --test cps_runtime --test script_handler_state --test script_resumed_hygiene --test script_bind -- --test-threads=2`
  が各 705、18、30、11 件成功した。計測用の release ライブラリに対する
  [cps_runtime の検査](../2026-12-31-jit-creation/release.sh) 705 件も成功した。
- `lean/` で `lean --trust=0 ../notes/verification/2026-12-31-node-storage/Node.lean` を実行した。
  [限定した補題](Node.lean)の `#print axioms` で `construct` は `propext`、
  `plain_set`、`update`、`read_after_update` は `propext` と `Quot.sound` に依存した。
  配置の選択と一項の更新を抽象化しており、参照の管理、Rust や JIT 全体の証明は含まない。
  同じ手順で [Columns](Columns.lean) の `advance` は `propext`、`read` と `retained` は
  `propext` と `Quot.sound` に依存した。書記素境界の正しさを仮定し、未分割の残りと
  読み出し済みの列の連結、必要な列まで進んだ後の添字参照と既読欄の保存を扱う。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --offline --locked -j2`
  が通った。組版の `Priced` と `letter` に既存の未使用警告がある。
  再現スクリプトは構文、計測入力と実装の再構成、各記録からの再集計を検査した。
  スクリプト全体の再実行、全ワークスペースのテスト、Lean 全体のビルド、Wasm 実行、
  JIT 無効版の時間比較は行っていない。
