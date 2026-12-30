# fold の関数フィールドと型引数を持つ構造体（2026-12-31）

比較元は `d8aaa359e4`。Lean のモデルは `a21865dd14`、関数の合流は
`370e6534c0`、入れ子の構造体は `039d4be2df`。

## 再現と結果

前回の[4行の例](2026-12-30-inference-intervals/README.md#別件の再現例)は
`check --types` で呼び出しを残しても
`bump: 'a -> std::data::map::map(int, ('a | int), '[]) where ('a | int): Add`
を表示し、`run` は `[(1, 18)]` を出力した。
型の合流を含む蓄積値では空の場合に備えて初期値と一段目の値を合流する。
このとき再構築された同一の比較関数が動的な選択に変わり、保存に失敗していた。
比較関数の捕捉と保護、境界の検査を照合して元の関数を保持する。

`cargo build --locked -p yu-core --features syntax,pdf --bin yuami` で作成した
開発用 CLI を `YUAMI_CACHE=off` で比較した。初期値、値の式、捕捉、比較順、
入力の長さを変えた手元の正常例 30 本（同一ソースの重複を除く）のうち、
旧版が拒否した 16 本が通り、既に通った 14 本では標準出力が一致した。
性能の計測は行っていない。代表例を次のテストに収録した。

- [ordered.rs](../../crates/yu-core/tests/script_rows/ordered.rs) で、重複キーの加算結果
  `[(1, 35), (2, 19), (3, 3)]`、引数から渡した辞書、昇順と降順の選択を
  スクリプト実行、CPS 実行、観測付き実行で照合した。
- [fold.rs](../../crates/yu-core/tests/script_rows/fold.rs) で、部分適用を保持する構造体について
  空、一要素、二要素の呼び出し順と、整数およびリストの結果を検査した。
- [products.rs](../../crates/yu-core/tests/script_rows/products.rs) で、固定した子の名義型と
  型引数を持つ親を扱った。宣言順や別名を変えても `wrap: 'a -> state 'a` と結果 `9`
  が一致し、未呼び出しでも別の名義型、異なる戻り型、未宣言の効果を拒否した。

## 検査

以下の Rust テストは合計 1,537 件で失敗なし。統計、CPS、ライブラリ単体テストは
下記の範囲に限定した。構文機能単独の検査などで既存の `Priced` と `letter` の未使用警告が出た。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --lib --features syntax
cargo check --locked -p yu-core --target wasm32-unknown-unknown --lib --features syntax
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_lists --test script_stored_arrows --test script_operation_callbacks --test fold -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cps_runtime -- callbacks:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats -- bioc_affinity::apply_damping bioc_dmm::empty_observation bioc_dmm::reject_invalid bioc_pca_graphics::a_panel bioc_vectors::integer_lengths stationarity::adf_compares weights::discrete_median --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- effects::callback:: --test-threads=2
```

```sh
cd lean
lake build --wfail Yulang.FoldCallback
{ echo 'import Yulang.FoldCallback'; grep -F '#print axioms Yulang.FoldCallback.' Audit.lean; } | lake env lean --trust=0 -DwarningAsError=true --stdin
```

`same_call` と `fold_prefix` の公理は `propext`、`Quot.sound`。
[モデル](../../lean/Yulang/FoldCallback.lean) は、同じキーが同じ保護付き呼び出しを表し、
同じ検査の反復が効果を含めて一回と等しく、蓄積値の保存と復元が往復することを仮定する。
Rust からキーを抽出する過程と VM との対応は未証明。Lean 全体の監査は実施していない。

## 別に残る例

次は比較元と修正後の両方で観測した。親の型変数と具体型を混ぜた
`struct State 'a {child:Child 'a int, value:'a}` では、`Child` を
`struct Child 'a 'b {x:'a,y:'b}` としても `Unsupported(TypeExpression)` が残る。
また、下の未宣言の `Missing` は `check --types` が `box: …` のまま受理する。

```yu
struct S 'a {extra:Missing,value:'a}
our box x = S {extra:1, value:x}
say 1
```
