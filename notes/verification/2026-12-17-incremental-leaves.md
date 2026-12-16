# 埋め込みの型が変わる編集（2026-12-17）

基点は `711a936c9`。[範囲編集](2026-12-17-incremental-ranges.md) の次に、
`our doc = '{前\eq;中\eq;後}` の片方の `\eq;` を `\count;` に替えた。
`eq` は文字列、`count` は整数。整数を描く実装だけが `say` を使う。

## 差し替える範囲

- 描画先が開いたままの引用をファイル直下で束縛し、埋め込みがすべて
  直接参照できる閉じたスカラーである場合を扱う。通常の推論が成功したときに
  [要求と葉の位置の対応](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/quote/slots.rs)
  を照合する。本文は先頭の一要求だけを数え、同じ変数を二度書いた埋め込みには別々の行を保つ。
- 次の入力で束縛の見出しと宣言環境を照合する。描画方法、段落化、本文要求の位置、
  結合の有無、要求数を保つ場合に、現在の束縛でスカラー型を調べ直す。
  形式が決める出力と他の要求の変数はそのままに、変わった要求の入力を差し替える。
  辞書選択には変更後の型を使う。`reused_requests` と `changed_requests` は
  前回との比較で、結合と段落化の追加要求は含まない。全体を解き直した場合は両方 0。
- [要求の保持](../../crates/yu-core/src/effect/nominal/syntax/script/rows/requirements.rs)
  には最初のスキームとそこから異なる要素だけを使う。過去の差分は連結しない。
  元の入力型に戻すと最初のスキームを共有する。宣言変更、関数呼び出し、捕捉など
  対応を確認できない場合は通常の推論に戻る。失敗した入力は次の編集の基準にならない。
- [§6 追補](../design/2026-12-15-unified-inference.md) の `Quoted.replace_demand` は
  一要素の置換と一括生成の一致、`replace_rows` は新しい辞書由来の行との一致を扱う。
  `replace_sound` は変更後の推論成功、宣言の妥当性、射影、Instance、EnvRel を仮定する。
  Rust の再利用判定や本文のまとめ方と Lean の対応は未証明。

## 計測

[paired_leaves](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/leaves.rs)
で埋め込み 129 か所の中央一つを交互に変更。本文の分を含め 130 要求中 129 を保持し、
1 件のキーを変更した。両側とも `inspect_edit` を使い、対照側だけ計測開始前に
引用の記録を消す。対照側には次回用の記録を再作成する時間も入る。同じビルド内での比較で、
旧版バイナリとの比較ではない。変更した名前の構文解析、推論、公開型の取得、実行コード
の構築までを含む。毎回、時間外に公開型、実行イメージ、評価結果と標準出力を照合した。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は上の Executable unittests 行のパス
taskset -c 4 "$binary" paired_leaves --ignored --nocapture --test-threads=1
```

Linux (WSL2)、i7-12700、rustc 1.100.1、release、CPU 4。ほかのビルドが並行。
計測 1 プロセス、実時間 0.079 秒、事前ビルド 77 秒。1 組を予熱とし、実行順を交互にして 3 組を測定。

| 検査 | 中央値 | 最小〜最大 |
| --- | ---: | ---: |
| 引用を解き直す | 7.025 ms | 6.999〜7.289 ms |
| 要求を差し替える | 3.638 ms | 3.516〜4.008 ms |

この入力で所要時間の中央値は約 48% 減った。名前を書き換えると構文解析は全文に戻る。
葉の検査、元の列との比較、戻り行のコピー、要求の具体化には依然として列長に比例する処理が残る。
変更箇所だけで全工程が済むという主張はしない。実行結果の再利用、差分組版、census 全体は測定外。

## 検証

- 一括推論と比べ、辞書変更で公開関数 `draw` に `[out]` が現れること、同じ変数の
  二つの出現の同時変更、取り消し、辞書不足・未定義名の診断と復旧、実装変更と計算を含む
  埋め込みでの再推論を検査した。
- Lean で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  CI の実行例 13 本が通った。追加した三定理の依存は `propext`、`Classical.choice`、
  `Quot.sound` の範囲内。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` を実施。
  `yu-core` の syntax 有効の lib と統合テスト 16 対象、`yu-playground` で
  1,004 件成功、6 件 ignored。上の計測は ignored の一つを別に実行したもの。
- `sh web/playground/scripts/build-wasm.sh` と `node web/playground/scripts/check.mjs`
  で Wasm 版の 11 例と範囲編集・再実行の検査が通った。
