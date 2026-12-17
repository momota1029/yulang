# 原稿内の局所定義と数式（2026-12-17）

対象は `92f50c7d9`。先行する再帰関数の変更 `a50bc953c` を含む。
印刷用の位置変換だけを `e0d67bdaa` で追加した。

## 見本の検算

```sh
cargo build --locked -p yu-core --release --features syntax --bin yulang
out=${CARGO_TARGET_DIR:-target}
"$out/release/yulang" run examples/yumark_math.yu > /tmp/yumark-math.html
python3 -B tools/census/yumark_math.py "$out/release/yulang" --browser chromium
```

[見本](../../examples/yumark_math.yu)の行内式が一つ、単独の式が一つ、
本文を分ける式が一つ、二行の式が一つある。[照合](../../tools/census/yumark_math.py)で
名前空間、表示形式、各式の内容、分数と平方根を確認した。
Chromium で `columnalign` だけに頼ると、左右のセルがそれぞれ中央に寄った。
`text-align` も指定し、二行が上下に分かれ、両方の等号の左端が
405.171875 CSS ピクセルにあることを確認した。座標そのものはフォントに依存するので
検査では二つの差を使う。`--browser` を省くと MathML だけを検査する。

[型と実行の回帰](../../crates/yu-core/tests/script_rows/math.rs)では、
局所定義を描画ごとに一度評価し、取得だけでは評価しないこと、
外の束縛が復元されること、整数と数式を区別することを検査した。
局所初期化で `say` を使い、単独の式を一つ描く引用の型は次のとおり。

```text
'a -> ['e, out] 'b where 'a: RenderBlock(math, effects = 'e), 'a: Format(block = 'b)
```

## 検証範囲

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  `cargo clippy --locked -p yu-core --features pdf --example typeset --no-deps -- -D warnings` は成功。
- `cargo test --locked -p yu-syntax -- --test-threads=4` はライブラリ 1,724 件成功、1 件無視、
  統合テスト 31 件成功。`a50bc953c` への早送りによる構文解析と Lean の変更はない。
- `cargo test --locked -p yu-core --features syntax,pdf --test typeset --test pagination --test list_program --test script_rows --test script_modules --test cli_input --test scripts --test script_lists --test script_reference_annotations --example typeset` は 821 件成功。
  位置変換の追加後は `--example typeset` の 4 件が成功した。`猫\$山\$雪` から
  表示上の各文字を原稿に戻し、二つのドル記号がそれぞれ二バイトの範囲を指すことを確認した。
- 既存の SVG、PDF のテキストとリンク、和文の 75 か所と欧文の合字の位置を再検査した。
  数式を PDF に描く機能は含まない。行分割と改ページは Lean と Rust で
  二段階 2,716 件、同時 2,640 件が一致した。
- Lean の `lake build --wfail`、`lake env lean --trust=0 -DwarningAsError=true Audit.lean`、
  CI 実行例 13 本が成功した。`Manuscript.Bindings.compound_demand` は公理なし。
  `Manuscript.Bindings.sound` は `propext`、`Classical.choice`、`Quot.sound` に依存する。
  [証明の対象](../design/yumark-typesetting.md#文書内の束縛と数式)は解決済みの列と
  別に与えた再帰プログラム。§6 の未対応は一般の宣言解決、一般の role 辞書、
  一般の payload、Rust の伝播とスキームの対応の 4 件で、今回の減少は 0 件。

## 回帰と時間

現行 examples 55 本、playground 11 本は release CLI で `check --types-full` と
`run --host native --print-roots` に成功した。[Y2 原文](../../tools/census/raw_runs.md)は
runtime 91/128 本成功、標準出力一致 72 本、負例の診断一致 24/28 本。
fixture なしは 66/101 本、Y2 の置換ありは 25/27 本成功。examples は 29/34 本成功し、
標準出力が一致したのは 25 本。

[固定 610 件](../../tools/census/runs.md)は型検査成功 312、失敗 298。
作業ディレクトリ名をそろえると前回と全件一致した。主な原因は Unknown 127、
InconsistentTypes 57、Syntax 43、Unsupported 39。実行成功 296、実行時失敗 16。
[入力別の記録](2026-12-15-check-types-census/dictionary-products/outcomes.csv)と成否の差はない。

`tools/census/inference_time` の release 計測は CPU 19 で各入力 3 回の中央値の合計。
共通の 193 件の推論は基準版 `301c0cfdf` が 53.021 ms、今回が 45.299 ms。
今回型検査に成功した 312 件の推論は 151.753 ms。Y2 の保存値もある正常例 264 件では
推論 136.098 ms、実行 82.167 ms。Y2 の保存値は build_poly 74,224.400 ms、
実行 14,757.864 ms で計測区間が異なる。

数式の見本は固定集合にないため、別に同じ計測器で確認した。CPU 19、最初の一回を
除く 21 回の中央値で `inspect_at` 全体は 1.355 ms、native 実行は 28.8 µs。
プロセス起動、prelude 構築、ブラウザでの描画は含まない。長い文書での増加率は未測定。
