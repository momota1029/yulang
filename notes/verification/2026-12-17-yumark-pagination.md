# 固定行の改ページと最適性（2026-12-17）

対象は `260882571`。[仕様](../../spec/yumark.md#固定行の改ページ確定最初の核に限定)と
[核の設計](../design/yumark-typesetting.md#固定行の計算と証明)を参照。

## 試し方

最初の数はページの容量、以降は各段落の行数である。

```sh
cargo run --locked -p yu-core --example paginate -- 6 3 4 6
```

出力は `pages=[5, 4, 4] cost=9`。各マスは行数を表す。

| ページ | 第 1 段落 | 第 2 段落 | 第 3 段落 | 使用 | 余り | 余りの二乗 |
|---|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 2 | 0 | 5 | 1 | 1 |
| 2 | 0 | 2 | 2 | 4 | 2 | 4 |
| 3 | 0 | 0 | 4 | 4 | 2 | 4 |

各断片が 2 行以上であり、前から詰めた 5・6・2 の費用 17 を下回る。
同点の `4 5` は `pages=[3, 2] cost=5`、分割不能な `2 3` は `no solution`、
空文書の `5` は `pages=[] cost=0` になる。容量や段落の行数に 0 を指定すると入力エラーとなる。
実行例の行数予算は 100 万行とし、超過は資源エラーとして報告する。
[ライブラリ](../../crates/yu-core/src/pagination.rs)では呼び出し側が予算を渡す。

## 検査

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo test --locked -p yu-core --features syntax --test pagination --test script_rows --test list_program
cargo clippy --locked --no-deps -p yu-core --example paginate --test pagination
cargo build --locked -p yu-core --example paginate
bin="${CARGO_TARGET_DIR:-$PWD/target}/debug/examples/paginate"
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Pagination.lean "$bin"
```

- 上の検査が成功した。対象の Rust テストは 5 + 639 + 9 件。10 万行の一段落を容量 40 で
  2,500 ページに分け、費用 0 になることも検査した。
- [独立な全列挙](../../crates/yu-core/tests/pagination.rs)は総行数 `N` が 0 から 10 の
  全段落分割と容量 1 から `N+1` の 10,241 入力を扱う。全ページ分割を列挙し、段落との
  共通部分を数えて許される配置を抽出する。最適なページ列、費用、解なしが Rust と一致した。
  別に 13 行で 3 ページ以内の合法な配置が設計の 6 通りと一致した。
- [Lean と Rust の照合](../../tools/census/Pagination.lean)は総行数 0 から 8 の全段落分割と
  容量 1 から 9 の組合せに、13 行の例と容量 `2^32−1` の例を加えた 2,306 入力で一致した。
- [Lean](../../lean/Yulang/Pagination.lean) の表の計算は構造再帰で停止する。最適性、
  解なしの必要十分条件、一意性は任意の段落列と容量で証明した。CI の Lean 実行例 13 本、
  公理監査（Yulang 105,512 宣言、SpecExamples 41 宣言）が成功した。新しい 7 定理の依存は
  `propext`、`Quot.sound`、`Classical.choice` の範囲に収まる。
- `12a18385f` の上に載せ直す前の測定対象は `7a71c5bd2`。両者の差は dots の手順書のみである。
  載せ直した後に整形、依存、workspace 検査、改ページテスト、Lean ビルドと 2,306 件の照合を再実行した。

この証明はすでに行数が決まった文書から始まる。Rust の全入力での対応、描画済みの
`flow_box` から行数への変換、文字の配置や PDF は未検証である。
§6 の未対応 4 項目（一般の宣言解決・role 辞書・payload、Rust の伝播とスキームの対応）は変わらない。

## 回帰と計測

release CLI で現行 examples 49 本と playground 11 本の `check --types-full` と
`run --print-roots --host native` が成功した。ファイル編集例の出力先は一時領域に複製した。
[原文計測](../../tools/census/raw_runs.md)は Y2 の fixture 置換を含む。runtime 91/128 本、
examples 29/34 本が正常終了し、標準出力一致は 72 本、25 本、負例の診断一致は 24/28 本。

固定 610 件は型検査成功 312、実行成功 296、実行時失敗 16。型検査失敗 298 の内訳は
Unknown 127、InconsistentTypes 57、Syntax 43、Unsupported 39、UnboundRoleRow 8、
Arity 4、BeforeInitialization 4、Unhandled 3、UnknownDeriveField、AmbiguousImpl、
NonExhaustiveCase、UnresolvedMethod、MissingImpl が各 2、Ambiguous、UnsatisfiedDerive、
ModuleLoad が各 1。成否と診断は[記録済みの各理由](2026-12-15-check-types-census/dictionary-products/outcomes.csv)
と一致し、公開型出力の差は 0 件だった。

[時間の手順](../../tools/census/runs.md)で CPU 19 に固定し、各入力 3 回の中央値を合計した。
基準版 `301c0cfdf` と両方で公開型が欠けず成功する 193 件の推論は 74.994 → 72.680 ms。
今回の型検査成功 312 件の推論は 221.555 ms。正常終了し Y2 保存値が揃う 264 件の
Y3 推論は 198.136 ms、実行は 88.515 ms。Y2 の build_poly は 74,224.400 ms、
実行は 14,757.864 ms。計測の一部は再検査と並行した。Y2 とは測定範囲が異なる。
いずれも改ページの計算時間を含まない。
