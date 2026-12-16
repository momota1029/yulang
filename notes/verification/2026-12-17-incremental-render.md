# Yumark で編集前の描画コードを再配置する（2026-12-17）

[前回](2026-12-17-incremental-references.md) の `1555361bf` を基点にした。
範囲編集後も、文字列を描くメソッドを全ての葉と枝で展開し直していた。
今回はこの部分の中間命令を再利用する。描画した文字列は保存しない。

## どこまで使い回せるか

- [差分処理](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental.rs)
  が宣言と束縛のヘッダを比較できる文書を対象とする。最後に成功した版から
  一致する環境の断片だけを引き継ぐ。失敗した版では置き換えない。
- [メソッド本体の検査](../../crates/yu-core/src/effect/nominal/syntax/script/attached/render.rs)
  では、型引数のない描画先について `RenderInline` の文字列用の辞書を選ぶ。
  結果は `str`、本体は引数と補間のない文字列リテラル、文字列連結に限定する。
  受け手や外の束縛を読む場合には、宣言した行が空でも再生成する。
  `JoinInline` は独立に検査する。結合時に `say` があっても葉は再利用できる。
- [描画の走査](../../crates/yu-core/src/effect/nominal/syntax/script/render.rs)
  では描画先と深さ、葉の個数が等しい木を後順で照合する。毎回、埋め込み自体は
  通常どおり処理する。新しい命令を発行せずに同じ文字列リテラルを得た葉と、
  左右両方の再利用に成功した枝が対象。編集で値が変わった葉とその祖先は再生成する。
- [命令の保存](../../crates/yu-core/src/effect/nominal/syntax/script/render/fragment.rs)
  では非公開の `Eval` による連結だけを残す。オペランドと戻り値は文字列定数か、
  部分木の中で既に発行済みのセルへの参照に限る。部分木の開始位置からの差を
  取るので、左側の命令数が変わっても右側の参照先を復元できる。

各節点はその節点で発行した分だけを持つ。保存領域は節点数と対象の命令数の和に比例し、
前の版との共有には参照カウントを使う。履歴をたどる連鎖は作らない。
今回も木全体の走査と実行用の命令列の構築があり、1 か所の編集時間は木の高さだけでは決まらない。

## 比較方法

[回帰と計測](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/render.rs)
の `paired_render` を使う。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は上の Executable unittests 行のパス
taskset -c 4 "$binary" paired_render --ignored --nocapture --test-threads=1
```

埋め込み 129 か所と本文 130 か所の中央で、`\eq;`（文字列）と `\count;`（整数）を
交互に指定した。両側とも `inspect_edit` に範囲と置換文字列を渡し、公開型と実行コードを
得るまでを測る。両側で位置表を使い、変更する辞書要求は 1 件。対照側だけ計測前に
前回の描画命令を捨てる。どちらにも次回用の保存処理があり、変更前のバイナリとの比較ではない。
各組で計測外に公開型、VM イメージ、実行結果と標準出力を照合した。

Linux (WSL2)、Core i7-12700、rustc 1.100.1、release、CPU 4。
1 組の予熱後、先に測る側を交互に替えて 3 組計測。実時間 0.045 秒、事前ビルド 77 秒。

| 描画コード | 中央値 | 最小〜最大 |
| --- | ---: | ---: |
| 再生成 | 2.767 ms | 2.696〜2.771 ms |
| 再配置 | 1.481 ms | 1.443〜1.706 ms |

この入力では中央値が約 46% 減った。全組で葉 258/259、結合 250/258、連結命令
1,516 個を再配置した。実行時間、組版、初回の保存コスト、メモリ使用量、census 全体は
今回の計測に含めていない。

## 検証

- [§6 追補](../design/2026-12-15-unified-inference.md) と
  [InlineCode](../../lean/Yulang/InlineCode.lean) の `relocate`、`replay_exact`、
  `image_exact`、`sound` を追加。保存した断片がそのキーに対する正しい生成結果である
  という前提を置く。Rust のキーと生成処理、VM との対応は未証明。
  `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI 実行例 13 本に成功。
  追加した定理の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` に成功。
  `yu-core` の syntax 有効の lib と統合テスト 16 対象、`yu-playground` で
  1,013 件成功、9 件 ignored。うち `paired_render` を別途実行。
  左側の命令数が変わる編集、結合の副作用、外の束縛や実装の変更、診断後の回復を
  一括処理と照合した。
- `sh web/playground/scripts/build-wasm.sh` と `node web/playground/scripts/check.mjs` に成功。
  Wasm の 11 例、UTF-8 の編集範囲、再実行などを検査した。
