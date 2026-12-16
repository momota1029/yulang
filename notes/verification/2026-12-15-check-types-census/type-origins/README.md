# 型を要求した箇所と値を供給した箇所

2026-12-16。実装は `555e6540c` と `9881cb87f`。[前回](../list-view/README.md) からの差を調べた。
Y2 の `a58eefc31:tests/yulang/cases.toml` の `type_annotation_mismatch` と
`missing_implicit_cast_parameter_use_site` を出発点にした。

```yulang
my f(x) = if x: 1 else: 2
f(42)
```

1 行目の条件 `x` が要求した型は `bool`、2 行目の `42` が供給した型は `int`。
この引数から要求を持つ入力ポートへの直接の辺があるので、呼び出し先 `f` も示す。
一方、`my n: int = id true` で `id x = x` のときは `int` と `true` を示す。
`id` 自体が引数を `int` に限定したと誤って報告しない。

## 実装と範囲

[§6](../../../design/2026-12-15-unified-inference.md#6-健全性の目標と照合) の結果から
出自の注記を消去できる。追加した探索は矛盾に到達する制約の位置を探すためのもので、
型や実行の規則は変えていない。Lean の変更と再検証は行っていない。
宣言解決、一般の role 辞書、一般の payload、Rust の伝播とスキームの対応は引き続き未完。

値の注釈や条件・ガードからスカラー型の要求を追跡する。直接の呼び出し先は
先頭の位置引数と識別子の組で確認できる場合に示す。関数として呼んだ非関数の形が
一意に判明する場合も扱う。Y2 と診断コードや全ての位置を一致させる検査ではない。
一般の構造型、辞書、エフェクト行については全ての制約の出自をたどれない。

[CLI と型検査](../../../../crates/yu-core/tests/script_shape_diagnostics.rs)、
[別ファイル](../../../../crates/yu-core/tests/script_modules.rs)、
[Wasm](../../../../web/playground/scripts/check.mjs)、
[ブラウザー](../../../../web/playground/scripts/browser.mjs) で検査した。
主診断を保持し、関連箇所を UTF-8 バイト範囲で渡す。別ファイルの引用には読み込み時の原文を使う。

## 原文と固定集合

[Y2 原文](raw.md) は runtime 128 件のうち型検査 102、正常終了 91、標準出力一致 72、
負例の診断一致 24/28。examples は 34 件中 29 件が型検査・正常終了し、25 件で
標準出力が一致した。[全 162 件の記録](raw.csv) は Y2 ハーネスの置換を含む。
[現行例](../module-paths/current.csv) は 58 件全てが公開型の省略なしで型検査・実行に成功した。

固定 610 件で前回との入力バイト、合否、公開型出力を比較した。全件一致した。
`check --types` の標準エラーのうち、作業用パスを揃えて変わったのは
[7 件](locations.csv) で、全て主診断の前に出自を追記したものだった。
バイト範囲から実際に切り出した原文を併記した。先頭の位置引数の制約から
呼び出し先を確認できたのはこのうち 3 件。コメント除去版も 1 件として数えた。

[全件の内訳](outcomes.csv) は成功 293、型検査失敗 301、実行失敗 16。
型検査失敗は Unknown 126、InconsistentTypes 57、Syntax 45、Unsupported 39、その他 34。
[未実行 317 件の理由](../list-view/reasons.csv) に変更はない。

## 検証

`cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
`cargo clippy --locked -p yu-core --no-deps --all-targets --all-features -- -D warnings`、
`cargo test --locked -p yu-core -p yu-playground --all-features`（1,508 件）が成功した。
Playground は `npm run build`、`node scripts/check.mjs`、`node scripts/browser.mjs` が成功した。

## 時間

CPU 19 で実行順を交替し、初回を除く 3 回の中央値を入力ごとに求めて合計した。
[直前の計測対象との比較](paired.csv) では、双方で型の省略なしに成功した 309 件で
`e85eaa41f` の 161.919 ms から 166.761 ms（約 3.0% 増）になった。
型検査失敗 301 件では 69.467 ms から 71.346 ms。計測対象の制約数は全件一致した。
増加が最大の `config-file-text/log_stats.yu` では一般推論の区間が最も増えた。
出自の記録にかかる時間だけを分離した計測ではない。

[基準版との比較](timing.csv) は双方で成功した 193 件で `301c0cfdf` の
54.782 ms に対し今回 46.726 ms。Y2 の保存値と比較できる 262 件では Y3 の推論
134.37 ms、実行 84.36 ms、Y2 の build_poly 73,717.90 ms、実行 14,750.86 ms。
Y2 と Y3 は計測区間が異なる。前回から原文の出力が変動したのは時計を使う 3 件だけだった。
