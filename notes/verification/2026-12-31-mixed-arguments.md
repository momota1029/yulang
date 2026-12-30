# 構造体の子の型引数と、反復中の格納

[前回の未解決例](2026-12-31-fold-fields.md) を `f0cd6af727` と `42bfc4dd88` で比較した。
CLI は `cargo build --locked -p yu-core --features syntax,pdf --bin yuami` で作り、
各入力を `YUAMI_CACHE=off yuami check --types example.yu`、受理時は
`YUAMI_CACHE=off yuami run example.yu` で調べた。

```yu
struct Child 'a 'b {x:'a,y:'b}
struct State 'a {child:Child 'a int, value:'a}
our wrap v = State {child:Child {x:v,y:10},value:v}
say: (wrap 5).child.y
```

比較元は `54..66: Unsupported(TypeExpression)`、修正後は `wrap: 'a -> State 'a` で出力は `10`。
`y:10` を `y:"wrong"`、最後の行を `say 1` に置き換えると、
比較元は `wrap: …` のまま通し、修正後は構築位置を `InconsistentTypes` で拒否する。
親の型変数の参照と、固定された引数の要求を分け、別名の展開後も宣言順で検査する。

```yu
struct S 'a {extra:Missing,value:'a}
our box x = S {extra:1, value:x}
say 1
```

比較元は `box: …`。修正後は `19..26: Unknown("Missing")`。
宣言ヘッダを登録した後で、型引数のある構造体も宣言元のスコープで調べる。
[名前の検査](../../crates/yu-core/tests/script_modules.rs) は別モジュールの非公開型、
型変数、前方参照、修飾名も扱う。

## 格納の切り分け

```yu
struct Child 'a 'b {x:'a,y:'b}
struct State 'a {child:Child str float, value:'a}
our wrap v = State {child:Child {x:v,y:10},value:v}
my xs = ["aa","bb"].map wrap
say: xs.map (\s -> s.child.x)
say: xs.fold 0.0 (\total s -> total+s.child.y)
```

子の型引数を両方固定しても、比較元は `map wrap` の `wrap` で
`Unsupported(ColonApplicationTail)` になる。修正後は `[aa, bb]` と `20.0`。
[回帰テスト](../../crates/yu-core/tests/script_rows/products/mixed.rs) では、
子を `type Item 't = Child 't float` 経由で `Item 'a` としても同じ出力を検査する。
評価済みの一要素に使う配置を、関数の型を開くための配置と並び全体の列の配置から区別する。
名前付きの項目を宣言順にたどり、入れ子の識別子を残す。
実行結果は `script.run`、`program.run`、`program.observe` で照合した。

## 検査

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked -p yu-core --lib --features syntax
cargo check --locked -p yu-core --target wasm32-unknown-unknown --lib --features syntax
cargo test --locked -p yu-core --features syntax,pdf --test script_rows --test script_modules --test script_lists --test script_nested_columns --test script_stored_arrows --test script_operation_callbacks --test fold -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cps_runtime -- callbacks:: closed_structure_field_names --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_input -- closed_structure_field_names --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_stats -- bioc_affinity::apply_damping bioc_dmm::empty_observation bioc_dmm::reject_invalid bioc_pca_graphics::a_panel bioc_vectors::integer_lengths stationarity::adf_compares weights::discrete_median --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- check_packet_layouts effects::callback:: --test-threads=2
```

上記の検査に成功した。Rust のテストは 1,808 件通過、失敗なし。
内訳は `script_rows` 1,210、`script_lists` 243、`script_modules` 164、
`script_nested_columns` 95、`script_operation_callbacks` 32、`script_stored_arrows` 3、
`fold` 2、絞り込んだ `cps_runtime` 44、`cli_input` 2、`script_stats` 7、ライブラリ内 6。
後の 4 群は指定したフィルタの範囲のみ実行した。ワークスペースの全テストは実行していない。
`cargo check` では `Priced` と `letter` の未使用警告が残る。

```sh
cd lean
lake build --wfail Yulang.MixedArguments
{ echo 'import Yulang.MixedArguments'; grep -F '#print axioms Yulang.MixedArguments.' Audit.lean; } | lake env lean --trust=0 -DwarningAsError=true --stdin
lake build --wfail Yulang.NamedPacket
{ echo 'import Yulang.NamedPacket'; grep -F '#print axioms Yulang.NamedPacket.' Audit.lean; } | lake env lean --trust=0 -DwarningAsError=true --stdin
```

[MixedArguments](../../lean/Yulang/MixedArguments.lean) の `specialize`、`child_eq_iff`、
`feasible_iff` の公理の和集合は `propext`、`Classical.choice`、`Quot.sound`。
[NamedPacket](../../lean/Yulang/NamedPacket.lean) の `restore` と `restoreFields` は公理に依存しない。
前者は解決済みの一階の型引数、後者は評価済みの有限木と後続の値を扱う。
Rust が作る制約や実行機のコードとの対応は未証明。Lean 全体の監査は行っていない。

## 残る境界

- 冒頭の例で項目型を `Child 'a _`、値を `y:"s"` とすると、比較元と修正後とも実行は `s`、公開型は `wrap: …`。関数引数や局所変数の `Child _ float` と異なり、ここでは親の宣言の中に穴がある。
- 子を `enum Result 'x 'y = good 'x | bad 'y` にし、`child:Result 'a int` に `Result::good v` を入れる場合も両版で `Unsupported(TypeExpression)`。今回の位置の対応は構造体に限る。
- `child:Child 'a (int,float)` に `y:(1,2)` を与えると、比較元の `Unsupported(TypeExpression)` が構築時の `InconsistentTypes` に変わる。`y:(1,2.0)` は修正後に `(1, 2.0)` を返した。項目の型引数そのものが `float` の場合の変換は検査したが、型引数の中の積に対する再帰的な数値変換は追加していない。
