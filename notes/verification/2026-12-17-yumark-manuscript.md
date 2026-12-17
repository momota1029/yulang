# ファイル末尾の原稿を二つの形式で描く（2026-12-17）

対象は `cd158dca5`。[確定した規則](../../spec/yumark.md#ファイル末尾の原稿と出力手順確定)と
[外から原稿の型を選ぶ将来案](../design/yumark-typesetting.md#原稿の型を外の処理系が選ぶ案未決2026-12-17)を区別した。
検査した作業ツリー `f0a61f257` との差は、先行する設計記録 `58ad7d722` の追加だけである。

## 手順と結果

```sh
cargo build --locked -p yu-core --release --features syntax --bin yulang
out=${CARGO_TARGET_DIR:-target}
"$out/release/yulang" check --types-full examples/yumark_manuscript.yu
"$out/release/yulang" run --host native examples/yumark_manuscript.yu
```

```text
build: 'a -> ['e, manuscript 'b] 'c where 'a: Render('b, effects = 'e), 'a: Format(block = 'c)
<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>
[行間と余白, 0 < x && x < 1]
```

[回帰テスト](../../crates/yu-core/tests/script_rows/manuscript.rs)では、
取得を二度行い、二つの形式で順に描く。取得時は何も出力されず、埋め込みは描くたびに
A、B の順で出力した。HTML 専用の図を印刷に使うと、元の `\figure;` の範囲で
`Unknown("RenderBlock")` となった。未使用の本文でも未知の名前を診断した。

[位置の照合](../../tools/census/yumark_positions.py)は『窓辺の猫』の本文を末尾へ移し、
`commands.yu` に切り出した `build` から描く。従来の引用式と中間出力、PDF がバイト単位で
一致した。両方の PDF で 75 か所の配置と、それぞれの原稿上の本文または見出し参照を照合した。
[前回の手順](2026-12-17-yumark-positions.md#見本の作り方)で再現できる。

## 実装と Lean

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings` が成功した。
- `cargo test -j 3 --locked -p yu-syntax -- --test-threads=4` はライブラリ 1,724 件成功、
  1 件無視、統合テスト 29 件成功。変更前の `18b40bb22` と変更後の双方で、
  §Yumark の `struct blocks 'b {items:list 'b}` だけが記録から漏れていた。
  `0be219f9d` で旧版から得た指紋一件を追加し、以前の全件を維持した。
- `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --test script_modules --example typeset`
  は 711 件成功。いずれも対象を限定したテストで、workspace 全体のテストではない。
- Lean の `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
  Lean CI の実行例 13 本が成功した。`Manuscript.sound` の公理は
  `propext`、`Classical.choice`、`Quot.sound`。行分割と改ページの照合では
  二段階 2,716 件、同時 2,640 件が一致した。
- [証明の範囲](../design/yumark-typesetting.md#試作の範囲)は与えられた描画手順の木と
  取得・描画の列に対するもの。実行する本体は別に与える。§6 の未対応は一般の宣言解決、
  role 辞書、一般の payload、Rust の伝播とスキームの対応の 4 件で変わらない。

## 回帰と計測

現行 examples は 52 本、playground は 11 本すべてが release CLI の
`check --types-full` と `run --host native --print-roots` に成功した。
[Y2 原文](../../tools/census/raw_runs.md)の runtime は 91/128 本成功、標準出力一致 72 本、
負例の診断一致 24/28 本。内訳は fixture なしが 66/101 本成功、Y2 と同じ置換ありは
25/27 本成功。examples は 29/34 本成功、標準出力一致 25 本。

[固定 610 件](../../tools/census/runs.md)の型検査は成功 312、失敗 298。
作業先の絶対パスをそろえると前回の結果と全件一致した。
[失敗の内訳](2026-12-17-yumark-pagination.md#回帰と計測)は同じで、
Unknown 127、InconsistentTypes 57、Syntax 43、Unsupported 39 が上位を占める。
実行は成功 296、実行時失敗 16 で、[各入力の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
との成否の差はなかった。

`tools/census/inference_time` の release 計測は CPU 19 で各入力 3 回の中央値を合計した。
共通で完全な公開型が出た 193 件の推論は基準版 `301c0cfdf` が 63.923 ms、今回が 58.205 ms。
型検査に成功した 312 件の推論は 184.783 ms。正常終了して Y2 の保存値もある 264 件では
推論 164.515 ms、実行 86.752 ms。Y2 の保存値は build_poly 74,224.400 ms、
実行 14,757.864 ms で計測範囲が異なる。今回は PDF の検算と一部並行した。
固定集合に末尾原稿は含まれず、原稿の編集後の再計算時間もこの測定からは分からない。
