# Yumark の検証済み命令列を編集後も共有する（2026-12-17）

[前回](2026-12-17-incremental-render-path.md) の `7492a98ae` が基点。
前回は変更経路以外の兄弟を構文木から読まずに済んだが、各文字列連結を
`Expr` に戻してから VM 本体と照合し、イメージ全体を再検証していた。

## 共有するもの

- [編集経路](../../crates/yu-core/src/effect/nominal/syntax/script/render/path.rs)
  が特定した閉じた兄弟を、前回の開始位置、今回の開始位置、セル数で表す。
  終端位置を後順で保存する。前の部分木で命令数が変わっても、今回のセル番号で
  子の出力を親に渡す。評価と公開の順序は変えない。
- [初期化子の格納](../../crates/yu-core/src/effect/nominal/syntax/script/render/cells.rs)
  では該当する中間式を省き、新しい式を詰めて持つ。直線的な生成に失敗した場合、
  編集経路で記録した断片から通常の式列を復元する。再帰する関数や型変数間の制約、
  handler の制御命令がある場合も通常の経路を使う。
- [直接生成](../../crates/yu-core/src/recursive/branch/specialize/straight.rs)
  では、前回の検査済みの命令バッファを `Arc` で共有する。
  各連結で読むセルまでの最大距離が共有範囲の先頭を越えないことだけを調べる。
  定数でない入力は範囲内の先行する文字列連結の結果に限定される。
  新しい初期化子は今回の型で検査する。制御ステップの検査も毎回行う。
- [再配置](../../crates/yu-core/src/recursive/branch/relocation.rs) は
  最初の配置からの差を今の版に持つ。過去の版へのリンクをたどらない。
  スクリプト実行時は VM が読み込み先にこの差を足す。外部用のイメージを要求された
  ときだけ絶対番号に展開し、通常の `Image::link` を通す。外部から読む形式は従来どおり。
  実行結果と出力は保存しない。

命令バッファは版をまたいで共有するが、各版で本体への参照列、配置情報、制御ステップと
公開先の列を作る。配置情報の照合もあるため全体は依然として線形。
64 ビット環境で各本体の配置情報は 16 バイト、描画操作の終端位置は 8 バイト。
書き出す場合は絶対番号のイメージも保持する。メモリ使用量や実行時の差は未計測。

## 比較

[paired_shared](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/render.rs)
で前回と同じ埋め込み 129 か所、本文 130 か所の中央の `\eq;` と `\count;` を取り替えた。
前者は文字列、後者は整数で描画時に出力を伴う。両側で同じ範囲編集 API と位置表を使い、
8 個の兄弟を再利用した。対照側だけ前回の中間式の展開とイメージ全体の検証を行う。
同じビルド内での機能の比較である。`inspect_edit` から公開型と実行可能なスクリプトを
受け取るまでを測り、書き出すイメージ、公開型、実行結果、標準出力の一致は毎回計測外で検査した。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は Executable unittests 行のパス
taskset -c 4 "$binary" paired_shared --ignored --nocapture --test-threads=1
```

Linux (WSL2)、Core i7-12700、rustc 1.100.1、release、CPU 4。
別のビルドも並行して実行。計測は release 1 プロセスで予熱 1 組、実測 3 組。
先に測る側を交互に替えた。実時間 0.034 秒、事前ビルド 84 秒。

| 方法 | 中央値 | 最小〜最大 |
| --- | ---: | ---: |
| 兄弟を展開してイメージ全体を検証 | 1,035 µs | 725〜1,183 µs |
| 検証済みの命令バッファを共有 | 460 µs | 452〜475 µs |

3 組とも共有側が速く、中央値の差は約 56%。対照側のばらつきが大きく、
前回の別ビルドの中央値 750 µs とは区別する。共有側は毎回 1,516 個の連結の展開と
命令の再検証を省いた。整数に替えると 746 個が元の位置から移動し、戻すと移動量は 0。
VM 本体は入口を含めて 1,517 個を共有し、新規生成はそれぞれ 43 個、40 個。
実行時間、初回のコンパイル、外部用のイメージの生成、組版、census 全体は計測に含めていない。

## 検証

- [§6 追補](../design/2026-12-15-unified-inference.md) と
  [InlineCode](../../lean/Yulang/InlineCode.lean) の `moved_exact`、`move_twice`、
  `shared_exact` により、内部の先行セルだけを読む文字列連結列について再配置の一致を示した。
  `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と CI 実行例 13 本が通った。
  追加定理の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  Rust の範囲の選択と VM の実行の正しさは未証明。
- 編集エラーとセッション破棄の後で各版を逆順に実行し、深さ 0 の打切り、深さ 1 の結果と
  標準出力、外部用イメージとその再読み込みを検査した。VM のテストでは 2 回の移動後の
  命令バッファの同一性を検査し、範囲外を参照する場合と連結以外の命令を含む場合の共有を拒否した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` に成功。
  `cargo check -p yu-core --no-default-features` も成功し、構文機能を外すと
  `unicode-segmentation` が未使用になるという警告が出た。
  `cargo test -p yu-core --features syntax --lib` と同統合テスト 16 対象、
  `cargo test -p yu-playground` で 1,020 件成功、11 件 ignored。うち `paired_shared` は別途実行。
- `sh web/playground/scripts/build-wasm.sh`、`node web/playground/scripts/check.mjs` に成功。
  Wasm の 11 例、範囲編集、再実行などを検査した。
