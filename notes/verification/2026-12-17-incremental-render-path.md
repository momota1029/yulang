# Yumark の編集経路と VM 命令の再利用（2026-12-17）

[前回](2026-12-17-incremental-render.md) の部分木ごとの再配置を含む
`150a5597e` を基点にした。比較対象も前回と同様に描画命令を再利用する。

## 入力と出力の境界

- [引用の位置表](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/quote/slots.rs)
  に物理的な格納位置と、連続した本文をまとめた後の葉番号を並べる。
  埋め込み 1 か所あたり 4 バイトから 8 バイトになった。
  前後のトークンを調べて 1 葉を占めると確認できる本文、または単純な参照名が
  1 トークンだけ変わる場合に使う。複数行の本文などでは通常の分割に戻す。
- [描画の経路](../../crates/yu-core/src/effect/nominal/syntax/script/render/path.rs)
  は直前の成功版と宣言環境を共有し、直接スカラーを参照するトップレベルの引用に限る。
  差分検査が特定した現在の引用と、前回の同じ位置・描画先・深さの描画を対応させる。
  経路外の兄弟は全体が保存可能だった場合だけ一括して使う。葉数 n の木の後順列は
  2n − 1 個の操作からなり、末尾が根である。すべての兄弟の根を先に検査し、
  一つでも欠けていれば全体を通常の手順で処理する。変更した葉は改めて評価し、
  親も左右の結果を受け取ってから処理する。中間命令は現在の配置に合わせて展開する。
- [直接生成](../../crates/yu-core/src/recursive/branch/specialize/straight.rs)
  は描画の記録がある差分コンパイルで、入口が定数を返し、他の関数や型変数の結合がなく、
  初期化子が固定したスカラーの定数、先行セルの読み込み、表示、文字列連結だけのときに使う。
  今回のオペランド、命令、出力型が一致した VM 本体はそのまま共有する。
  先行セルの型が不明な場合や再帰関数がある場合などは通常の型制約のグラフを構築する。
  直接生成でも `Image::link` による検証と `check_steps` は行う。実行結果の共有はない。

位置表の検索と経路の確認は O(log n)。平坦な中間命令の展開、VM 本体の比較と
イメージ検証は全体に比例する。編集からコード取得までが対数時間になったとは言えない。

## 計測

[paired_path](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/render.rs)
で `inspect_edit` の呼び出しから公開型と実行コードの取得までを測った。
埋め込み 129 か所と本文 130 か所の中央で `\eq;`（文字列）と `\count;`（整数、描画時に出力）
を交互に指定した。両側で範囲編集と辞書要求の位置表を使い、1 要求だけを変更する。
同一バイナリの対照側だけ経路と直接生成を無効にした。
毎回、時間外で公開型、VM イメージ、実行結果と標準出力の一致を検査した。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は上の Executable unittests 行のパス
taskset -c 4 "$binary" paired_path --ignored --nocapture --test-threads=1
```

Linux (WSL2)、Core i7-12700、rustc 1.100.1、release、CPU 4。
別のビルドも並行して実行。release 計測は 1 プロセスで予熱 1 組、
計測 3 組、先に測る側を交互に替えた。実時間 0.035 秒、事前ビルド 79 秒。

| 方法 | 中央値 | 最小〜最大 |
| --- | ---: | ---: |
| 全葉を照合してグラフを生成 | 1,384 µs | 1,337〜1,400 µs |
| 経路をたどり VM 本体を直接生成 | 750 µs | 705〜777 µs |

この入力では中央値が約 46% 減った。両側で再利用した描画命令は 1,516 個で、
葉 258/259 と枝 250/258 に対応する。変更した葉から根までの兄弟 8 個を一括処理し、
VM 本体は各回 771 個を共有できた。整数の描画があると後続の参照番号がずれる。
別途、文字列の編集で命令の配置が変わらなければ 1 個の本体だけを再生成する例も検査した。
経路と直接生成それぞれの寄与、初回の時間、メモリ、実行時間、組版、census 全体は未計測。

## 照合

- [§6 追補](../design/2026-12-15-unified-inference.md) に対応する
  [InlineCode](../../lean/Yulang/InlineCode.lean) の `splice_exact`、`path_image`、
  `append_exact` が通った。`lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  CI の実行例 13 本に成功。追加した定理の公理は `propext` と `Quot.sound` の範囲内。
  兄弟とキャッシュの対応、Rust の生成・検証と核の対応は未証明。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` に成功。
  `cargo test -p yu-core --features syntax --lib`、同統合テスト 16 対象、
  `cargo test -p yu-playground` で 1,018 件成功、10 件 ignored。
  上記の計測と `paired_render` は別途テストとしても実行した。
  先頭と末尾、32 個の格納境界の前後、複数行の本文、兄弟の副作用、再帰関数との混在を
  一括生成と照合した。
- `sh web/playground/scripts/build-wasm.sh` と `node web/playground/scripts/check.mjs` に成功。
  Wasm の 11 例、範囲編集と再実行を検査した。
