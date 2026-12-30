# 手順と検証範囲

[結果](README.md) と [測定計画](plan.md) を参照。

## 環境と再実行

Linux、Intel Core i7-12700、rustc 1.100.1、Python 3.14.4、Node 26.14.0。
基準 `72a4fc1341` のアーカイブと、その `crates/yu-core/src` に `60e353a176` の変更を
適用した版を使用。Cargo.lock 固定の release、通常は `syntax,pdf`、JIT は `syntax,pdf,jit`。
ディスクキャッシュ無効。論理 CPU 6 に固定し、Callgrind は CPU 4 で別に実行した。
ホスト上で並行したビルドがある。起動・ソースの読み込み・コンパイルは各実行時間に含めない。

リポジトリのルートで、存在しない出力先を指定する。

```bash
bash notes/verification/2026-12-30-ssa-callbacks/replay.sh /tmp/yuami-callbacks 6 4
```

[一括手順](replay.sh) は新規ビルド先を使用。実測では既存の依存を再利用し、
各構成の yu-core を再ビルドした。外部ドライバで重複していた mimalloc と Wasm の yu_core は
Cargo が選んだライブラリを指定した。日常例の計測と長い追試には、以前の
[16 本の抽出手順](../2026-12-30-ssa/controls.py) と外部の `V2/ev`、`EVIDENCE` にある
`yuami.rs`、`timer.rs`、`build.sh` を使う。これらの外部素材がなければ該当部分は省かれる。
今回詳しく比較した [3 本のソース](daily/) は抽出後のもの。
Wasm には `wasm32-unknown-unknown` と wasm-bindgen-cli 0.2.130 を使う。

## 計時

- [15 本の生成と参照計算](rivals.py)、[Node](rivals.js)、
  [計時](measure.py)、[レジスタ実行](../2026-12-30-ssa-adoption/bench.rs)。
  各例・実行系を独立したプロセスで 4 組、実行系の順を交互に反転する。
  Yuami は各 8 回、Python と Node は各 24 回。初回と、後半 4 回または 12 回の中央値を
  各組の値とし、その中央値・最小・最大を報告した。全 4,800 出力と Yuami の経路を照合。
  新経路での各一歩は定数個の計算と列の参照で、反復数に比例する。列の生成も計時に含む。
  戻り順の実行では自己呼び出しごとのスタックを保持しない。打ち切り時の実行は
  25,002 回で、JIT 初回は先頭 2,048 回の直接評価後に 22,954 回を機械語で実行する。
- [既存 15 本](../2026-12-30-ssa-sequences/cases/) は `--prior` で新旧 2 構成ずつを 2 組。
  [生値](prior.csv) を参照。最初の試行では旧 JIT もすでに機械語で動くことを検査側が
  考慮せず 3 プロセスで停止。検査を直して 120 プロセスすべてを取り直した。
- [日常例](../2026-12-30-ssa-adoption/interleave.py) は新旧・2 構成の 4 プロセスで
  各 4 回ずつ 6 巡、順序を交互に反転する。24 回の中央値を 1 組とし、2 組を予熱、8 組を
  本測定とする。独立した 4 セッションを [集約](../2026-12-30-ssa-sequences/daily.py)。
  [1](interleave.csv)、[2](interleave-2.csv)、[3](interleave-3.csv)、[4](interleave-4.csv)。
  [追試](stable.py) も同じ方法で、既存 15 本を 2 セッション、単語集計を 4 セッションとした。
- [口座・ログ比較](everyday.py) と [Node](everyday.js) は 4 実行系を 4 組、順を反転。
  [各 48 回](everyday.csv) の後半 24 回の中央値を各組の値とした。
  口座の初期値とログ本文は毎回生成する。更新と最後の集計、ログの生成と解析はそれぞれ
  入力件数に比例する。Python は組のリスト、Node はオブジェクトの配列を使う。
- 命令数は [7 本](../2026-12-30-ssa-sequences/instructions.sh) と [追試 4 本](inspect.sh)
  の通常版を各 1 回。Callgrind の `count::measured` 以下を集計して出力を照合した。
- [外枠](meter.tsv) は対象・秒・終了コード。主比較 360、旧入力 3 + 120、日常例 16、
  旧入力追試 8、口座・ログ 32、単語集計 16、命令数 14 + 8 の計 577 起動。
  合計 289.54 秒。ビルドと計時外の検算は別。

## 正しさの検査

- 新旧それぞれの通常版と JIT 版で [既存の検査](../2026-12-30-ssa-adoption/verify.sh)、
  [配列と末尾呼び出し](../2026-12-30-ssa-sequences/check.sh)、[今回の検査](check.sh) を実行した。
  既存 311、156、10 本と、前回・今回の 131 回版を各 15 本。Script、通常実行、
  観測実行を比較。深さの検査は各構成 3,732 + 2,040 + 180 + 180 件。
  従来の 120 本の経路表も比較した。新旧の 15 本ずつについて大入力は観測実行と照合し、
  両サイズの CLI 出力を参照値と比較した。
- [Wasm](../2026-12-30-ssa-adoption/wasm.sh) は Node 上で、既存 15 本と前回・今回それぞれの
  2 サイズ各 15 本、計 75 本をレジスタ評価の初回と再訪、Playground の `run` と `rerun` で検査。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  yu-core の既定機能なし・`ssa` 指定の check を実行。workspace で `Priced` と `letter` の
  未使用警告が出た。通常版の 14 テスト群 1,428 件、JIT 版の 3 テスト群 726 件、
  関連するライブラリテスト 31 件を検査。最後に追加した再入テストを含む
  [対象テスト](../../../crates/yu-core/tests/cps_runtime/ssa/callbacks.rs) は通常版 6 件と JIT 版 7 件を再実行した。
  初回 JIT の打ち切り検査で直接評価分を機械語に含めた期待を修正した。答えの変更はない。
- `cli_cps` の `printing_new_headings_and_display_math_reuses_only_literal_inputs` は初回に
  キャッシュの更新時刻が変わった。出力照合は成功した。単独再実行と通常版 14 群の再実行では通り、
  リリース版の新旧でも同じ見出し・数式編集で時刻は変わらなかった。発生条件は未特定。
- Lean は `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI の 24 実行例。
  `RegisterLoops.Callback.bind` は公理依存なし。`inline_fold` と `unwind` は
  `propext`、`Quot.sound` に依存。監査に `sorryAx` なし。各一歩の対応などを仮定した補題で、
  Rust の具体的な変換や機械語生成の検証は範囲外。

## 公開時の統合

公開直前に `origin/main` が `c9d4a65268` へ進み、検査専用の入口と純粋な呼び出しの共有が
加わった。その上に変更を載せ直した。`60e353a176` の実行系の差分を比較元へ適用し、
計測時の `crates/yu-core/src` と全ファイルが一致することを確認した。
上記の速度比較・Wasm 試験は比較元を固定した版の値。合流後にも fmt、依存グラフ、
workspace、Lean のビルド・公理監査・24 実行例と JIT の `cps_runtime` 679 件を再検査した。
通常版の `cps_runtime` 673 件、`script_order` 32 件も通った。
関連するライブラリテストは合流先の 7 件を含めて 38 件が通った。

その後、組版などの更新を含む `022aa4fcb3` の上に載せ直した。直前の検証版と
`crates/yu-core/src/effect`、`crates/yu-core/src/recursive`、`crates/yu-core/tests/cps_runtime`、
`lean` の各ツリーが一致することを確認した。上記の基準からの実行系の差分も変わらない。
直前の検証でビルドしたテストを新しい作業ツリーで再実行し、通常版の SSA 35 件、JIT 版 41 件、
ライブラリ 38 件が通った。
この版で改めて `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が通った。
