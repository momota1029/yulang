# 比較と再実行の手順

[結果](README.md) と [計測前の計画](plan.md) を参照。

## 環境と対象

Linux x86-64、Intel Core i7-12700、rustc 1.100.1、Python 3.14.4、Node 26.14.0、
OCaml 4.14.2、Valgrind 3.26.0。Cargo.lock 固定の release、通常版は `syntax,pdf`、
JIT 版は `syntax,pdf,jit`。JIT 有効時にも、すべての処理が機械語生成の対象になるわけではない。
ディスクキャッシュを無効にした。タイム計測は論理 CPU 6、Callgrind は CPU 4 に固定。
他のビルドや検査も並行したため、小さい時間差の解釈には注意がいる。

`6085a8473f` のアーカイブと、そこに `dbcb5cdde0` までの 3 件の実行器の差分を適用した
版を比較した。独立に進んだ型検査の変更を時間差に含めないためである。計時用のソースを
固定した後、`#[cfg(test)]` 内にテストを 2 件追加した。ビルドでは依存を再利用し、
構成ごとに yu-core をクリーンビルドした。再実行するときはリポジトリのルートで、
新規の出力先を指定する。

```bash
bash notes/verification/2026-12-30-map-and-text/replay.sh /tmp/yuami-map-text 6 4
```

[一括手順](replay.sh) は通常版と JIT 版でビルド先を分ける。計時には上記の言語処理系を使う。
Wasm には wasm32-unknown-unknown と wasm-bindgen-cli 0.2.130 が必要。
[リンク](link.sh) では CLI と同じアロケータを使う。実測で複数の mimalloc が残ったビルド先では
Cargo が選んだ `libmimalloc-f291bfb0a7413c49.rlib` を `MIMALLOC` で指定した。
日常例 16 本の再計測には前回と同じ `V2/ev` の入力が必要。
既定の `V2` は `~/.cache/yuami-bench-2026-12-30/v2`。手元にないときは
16 本の実行を省き、ログ・口座の比較は[収録した入力](../2026-12-30-ssa-callbacks/daily/)を使う。

## 何を測ったか

- [頻度表](../2026-12-30-architecture-trials/map/words.py) は ASCII 4,096 語の文字列を
  空白で分割し、件数を数え、全キーの `長さ × 件数²` を加算する。語の種類数を変えて、
  ほぼすべての操作が置換になる場合と、新規追加ばかりになる場合を比較した。
  Yuami は永続 AVL、Python は組み込み dict と永続 AVL の両方、Node は Map、
  OCaml は Map.Make(String) を使う。異なるコレクションの特性も時間に含む。
  入力の読み込みは計時外。各言語内で 2 回予熱後 4 回を測る。3 周で順序を反転し、
  プロセスごとの中央値を集約した。Yuami は `say` の出力も時間に含む。
- [個別例](prepare.py) は [計時用の実行器](driver.rs) で CLI と同じ `RunInput` を準備する。
  ソースの読み込み・コンパイル後、毎回新しい VM と出力バッファで最後の出力までを測る。
  [13 本の比較](paired.py) は各版 1 プロセスを保ち、4 回ずつ順序を反転しながら
  16 回で 1 組とした。予熱 1 組と本測定 6 組を 3 セッション。各組、各セッション、
  全体の順に中央値を取る。時間比は対応するセッションごとの比から求める。
  `base` と `plain` が通常版の旧・新、`before` と `jit` が JIT 版の旧・新。
- 辞書 4 本は 1,021 組の生成と構築を含む。`create` はさらに件数と走査結果、
  `probe` は 16,384 回の検索、`remove` は 511 回の削除、`replace` は 2,048 回の置換。
  更新後は元の木と新しい木の両方を走査する。`score` は 4,500 語の長さに関数を適用する。
  `append`、`captured`、`partial`、`four` は 8,192 回関数を適用し、結果をリストに追加して合計する。
  `generate` は 1,500 行を組み立てて長さを求める。`parse` は同じ本文のリテラルから集計する。
  `log` は生成から集計まで。個別の時間はそれぞれに付随する処理もあり、合計とは一致しない。
- [日常例](../2026-12-30-ssa-adoption/interleave.py) は 24 回で 1 組、予熱 2 組と
  本測定 8 組を 4 セッション。[集約](../2026-12-30-ssa-sequences/daily.py) では各セッションで
  新旧の時間比の幾何平均を取り、その中央値を使う。
  [ログと口座の他言語比較](../2026-12-30-ssa-callbacks/everyday.py) は予熱 24 回、
  本測定 24 回、順序を交互にして 4 周。全例でデータの作成も含む。
- [Callgrind](instructions.sh) はプロセスごとに 1 回予熱し、2 回目の実行を囲む関数の
  子呼び出しを含む命令数を読む。通常ビルドの比較で、実時間とは別に集計した。
  実測は旧版と新版を別に走らせて表を結合した。

- [追加の比較](focus.txt) は通常版の 3 本、各版 1 プロセスで 4 セッション。
  予熱と本測定の組数は 13 本と同じ。命令数は [3 本用の手順](inspect.sh) で計測した。
  [4,096 種類の切り分け](distinct.sh) は新版の通常版で、最後の畳み込みを残す場合と
  件数で置き換える場合を測った。
- [計時した区間](meter.tsv) は合計 342.94 秒。対象プロセス数は頻度表 90、
  個別例 12、日常例 16、ログと口座の比較 32、追加の時間計測 8、命令数 8 + 2 + 6、
  計 174。計時区間の合計には起動、計測用スクリプトや一部のリンク時間も含む。
  処理系自体のビルド、通常のテストと非計時の検算は除いた。

## 検算

[検算手順](check.sh) で次の 67 本を扱う。旧・新の通常版と JIT 版のそれぞれで、
Script、レジスタ実行、観測用の実行の出力とエラーを比較し、版・構成間でも一致した。
[結果一覧](outputs.tsv)。54 本は呼び出しの深さ制限を変えた 12 条件でも検査し、
648 件の結果が全構成で一致した。CLI では独立した期待値のある 30 本を照合した。
新版の [Playground](play.cjs) は Node 上の Wasm で `run` と `rerun` を実行し、
通常終了の 65 本は出力、残る 2 本はエラーの文言を照合した。

- [既存の 36 本](../2026-12-30-architecture-trials/map/cases.py) は入力長、キーの移動、
  左右の回転、比較関数、算術、効果、ゼロ除算、Unicode などを変える。
- [追加の 18 本と計測用の 13 本](prepare.py) は部分適用、捕捉した値、引数の順序、
  継続の再開、整数の桁あふれ、出力断片と空欄、状態の更新、途中の abort、
  古い根と新しい根の値、レコードや文字列の集計を扱う。
  `captured-int` の外側の引数 `delta` は `int` と注釈した。注釈を省くと旧版で
  `Unsupported(MlArgument)` になる例は型推論の担当に共有した。
- [OrderedTree](../../../lean/Yulang/OrderedTree.lean) の `Update.change_exact` と
  `Update.snapshots` は平衡な木と純粋な比較などを仮定した結果。
  `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例 24 件を検査した。
  この 2 補題の公理依存は `propext`。Rust の命令列の認識、参照管理や復帰までの証明は含まない。

## 統合後の回帰

`7807094cc5` に実装を載せ直し、以下の対象を検査した。リリースビルドの比較で使った
`6085a8473f` との差は別担当の型検査・Lean・記録の変更である。

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`。
  yu-core の `--no-default-features` と `--features ssa` でも `cargo check` が通った。
  構成により組版関連の `Priced` と `letter` に未使用の警告が残る。
- `cargo test -p yu-core --features syntax,pdf` で `cli_cps`、`cps_runtime`、
  `script_arrays`、`script_casts`、`script_handler_state`、`script_list_ports`、
  `script_list_view`、`script_lists`、`script_msplit`、`script_nested_columns`、
  `script_order`、`script_patterns`、`script_reference_annotations`、
  `script_resumed_hygiene`、`script_rows`、`script_text` の 16 ターゲット、計 2,655 件。
- `syntax,pdf,jit` で `cps_runtime`、`script_handler_state`、
  `script_resumed_hygiene` の 727 件。通常版のライブラリテストで `machine` の
  `comparison`、`ordered`、`lines`、`transfer`、`value` の `block` と `text`、
  `primitive::fields` の関連テスト 32 件。
- ワークスペース全体のテスト、全入力の JIT 化、ブラウザ上の UI、組版の速度は
  今回の検証に含めていない。
