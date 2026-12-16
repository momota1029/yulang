# Yumark の段落列と空の文書（2026-12-17）

対象は `7b8b0ef6a`。[仕様](../../spec/yumark.md)と[核への対応](../design/yumark-typesetting.md#段落列からの辞書要求と実行)を参照。

## 同じ引用を二度描く

[二段落の例](../../examples/yumark_blocks.yu)の出力は [CLI の例](../../examples/README.md#一つの引用を-html-と印刷用の段落列に描く)
と同じ。HTML は本文をエスケープし、印刷側は二つの文字列をそのまま保持する。
`layout` は `() -> flow_box`、`web` は `() -> str` となる。
印刷用の値を組版して PDF に出力する処理はまだない。

- [Rust の回帰](../../crates/yu-core/tests/script_rows/inline_tree.rs)で空白のみ、空、一段落、複数段落、100 段落の型、
  単独の埋め込み、集約時だけ使う effect、辞書の要素型違い、宣言の不在・形・import を検査した。
  集約の `watch` と段落の `out` を分けると、三段落の行は `[out, watch]`、空なら `[watch]`。
- [Wasm の検査](../../web/playground/scripts/check.mjs)で 2 → 3 → 1 → 0 → 2 段落の編集結果と
  毎回の再実行の型・出力を照合した。さらに `say` して文字列を返す埋め込み二つに置き換えると、
  CLI と Wasm の両方で各描画の前に A、B がこの順で一度ずつ出力され、両方の関数の行に `out` が現れた。
- 手書きの `our doc f = f.render_block (blocks {items:["A","B"],})` でも
  `blocks str` の実装で描けるが、この一般の適用を含む関数の公開型は `…` だった。
  引用で用いる受け手の関連型からの具体化と、任意の型適用の辞書推論を区別する。

## 核と検証範囲

[BlockDocument](../../lean/Yulang/BlockDocument.lean) の五定理を監査した。
`draw_split` の依存は `propext` と `Quot.sound`、`sound` はさらに `Classical.choice`。
`lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`
（Yulang 105,366 宣言、SpecExamples 41 宣言）、CI の実行例 13 本が成功した。
§6 の未対応は今回 0 項目減。宣言の一般的な解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応が残る。とくに `sound` に渡す核の本体と、引用の描画計算を結ぶ証明は残る。

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
playground の Wasm ビルドと Node 検査は成功。release CLI で現行 examples 49 本と
playground 11 本が `check --types-full` と `run --print-roots --host native` に成功し、
公開型の欠落はなかった。ファイル編集例の作業先は一時領域に複製した。

`yu-core` と `yu-playground` の全機能のテストを分けて実行し、以前からの不一致を二つ確認した。

- `list_program` は `83c3a8417` で導入済みの文字列の復号に対して拒否を期待していた。
  変更前のライブラリでも実際の値は改行を含む。持ち主の承認に従い `702be7cbb` で
  [§3.1](../../spec/03-expressions.md) の値を直接検査した。再検査は `list_program` 9 件、
  `script_rows` 639 件すべて成功。
- `script_suffix::each_delimiter_consumes_one_occurrence_even_across_procedure_boundaries` は
  五重の `both` で通常の debug ビルドだけ `316..327: Syntax` となる。変更前 `158f68022` でも再現。
  release ライブラリ、または次のようにパーサーだけを最適化すると 15 件すべて成功する。
  パーサーのスタック予算とテストは変更していない。通常の debug での失敗は未解消。
- 追加の `cargo clippy -p yu-core --all-features --tests --no-deps` は既存箇所に 5 警告。
  `-D warnings` では失敗する（`unused_unit`、`type_complexity`、`too_many_arguments`、`chunks_exact_to_as_chunks` 2 件）。

```sh
cargo test --config 'profile.test.package.yu-syntax.opt-level=1' --locked -p yu-core --features syntax --test script_suffix
```

## 原文と固定集合

[原文の手順](../../tools/census/raw_runs.md)で Y2 保存出力と照合した。runtime 91/128 本、
examples 29/34 本が正常終了し、標準出力はそれぞれ 72 本、25 本で一致。負例の診断一致 24/28。
Y2 の fixture 置換を含み、移植は含めない。各入力の成否と一致判定は[前回](2026-12-15-check-types-census/dictionary-products/raw.md)と同じ。

固定 610 件は型検査成功 312、実行成功 296、実行時失敗 16。型検査失敗 298 の内訳は
Unknown 127、InconsistentTypes 57、Syntax 43、Unsupported 39、UnboundRoleRow 8、
Arity 4、BeforeInitialization 4、Unhandled 3、UnknownDeriveField、AmbiguousImpl、
NonExhaustiveCase、UnresolvedMethod、MissingImpl が各 2、Ambiguous、UnsatisfiedDerive、
ModuleLoad が各 1。各入力の公開型出力、型検査・実行の成否、失敗の診断を前回と照合し、
[個別の理由](2026-12-15-check-types-census/dictionary-products/outcomes.csv)に変更なし。

## 時間

[計測手順](../../tools/census/runs.md)に従い CPU 19 に固定。各入力 3 回の中央値を合計した。
ビルドと試験が終わった後の再計測で、基準版 `301c0cfdf` と両方で型が欠けず成功した
193 件の推論は 57.308 → 51.216 ms。今回成功した 312 件で推論 166.387 ms。
正常終了し Y2 記録が揃う 264 件の Y3 推論は 148.523 ms、実行 87.114 ms。
Y2 保存値の build_poly は 74,224.400 ms、実行は 14,757.864 ms。計測範囲は異なる。
他の試験と重なった初回は 193 件で 70.950 → 65.588 ms、264 件で推論 195.495 ms、実行 93.732 ms。

同じ計測用バイナリで二段落の例の本文を `abc` の反復（空行区切り）に変えた。
各 8 回中初回を除く 7 回の中央値。単位は µs。推論は `report.py` と同じ 4 区間で、実行時間は含まない。
文書関数までの列では `our layout` 以降を除外した。二形式の列は双方の呼び出しと表示を含む。

| 段落 | 文書関数までの推論 | 二形式を含む推論 |
|---:|---:|---:|
| 2 | 510 | 823 |
| 16 | 327 | 1,276 |
| 64 | 386 | 2,843 |
| 256 | 389 | 7,842 |
| 1,024 | 564 | 36,989 |

文書関数までの公開型と制約カウンタは全行で同じ。二形式では閉じた計算の制約数が増える。
この測定は同種の本文を繰り返した場合に限る。任意の埋め込みの計算量や差分組版時間を示さない。
