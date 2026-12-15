# 標準モジュールと参照を使うコールバック

2026-12-15。[計測方針 §5](../../plan/2026-12-15-check-types-census-and-direction.md) に従い、[前回](entry.md) の再計測（Y3 `af140189f`）と `d91435da7` を比較した。Y2 の入力は `main` の `a58eefc31`。比較には通常の dev ビルドを使用した。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
python3 tools/census/check_types_census.py /tmp/yu-census --bin target/debug/yulang --migrated
```

## 通過件数と最初の失敗

通過は公開型の末尾に `…` がない成功で、公開宣言のないファイルも含む。「…」の列は省略を含む成功。診断は最初の失敗のみで、意図した拒否も含む。移植版は別群とし、元の600件と混ぜない。

| 群 | 入力 | 通過（前 → 後） | … | 最初の診断と件数 |
|---|---:|---:|---:|---|
| `main__examples` | 34 | 16 → 17 | 1 | Unsupported 8、Syntax 4、Unknown 3、ModuleLoad 1 |
| `main__tests_yulang_regressions_diagnostics` | 54 | 6 → 6 | 1 | Unsupported 19、Unknown 11、Syntax 9、InconsistentTypes 5、Arity 3 |
| `main__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `main__tests_yulang_regressions_runtime` | 128 | 23 → 38 | 0 | Unknown 52、Unsupported 23、InconsistentTypes 8、Syntax 4、Unhandled 2、NonExhaustiveCase 1 |
| `main__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |
| `migrated__tests_yulang_regressions_runtime` | 10 | — → 8 | 0 | Unknown 2 |
| `playground` | 11 | 8 → 8 | 0 | InconsistentTypes 2、Arity 1 |
| `spec` | 169 | 46 → 46 | 1 | Unknown 52、Syntax 32、Unsupported 32、BeforeInitialization 2、InconsistentTypes 2、ModuleLoad 1、Unhandled 1 |
| `stripped__examples` | 34 | 16 → 16 | 1 | Unsupported 8、Unknown 4、Syntax 4、ModuleLoad 1 |
| `stripped__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `stripped__tests_yulang_regressions_runtime` | 128 | 27 → 37 | 0 | Unknown 53、Unsupported 23、InconsistentTypes 8、Syntax 4、Unhandled 2、NonExhaustiveCase 1 |
| `stripped__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |

元の600件中、通過が26件増えた。既存の成功例（省略ありを含む）はすべて成功し、型の標準出力も同じだった。仕様の節は行番号の移動を除いて照合した。Y2 の runtime と diagnostics の失敗を要求する `check` について、先頭の原因と該当文字列は前回と同じだった。[前回の診断差](entry.md#追加照合2026-12-15) は残る。

## Y2 の元ファイルで新しく通ったもの

新たに型が付いた runtime 15件をすべて `yulang run --print-roots` で実行した。14件は標準出力・標準エラーが `main:tests/yulang/cases.toml` と一致した。`list_first_last` は値の並びが同じで、表示が Y2 の `opt::just(7)` に対し Y3 は `opt::just 7`。期待値は変更していない。

| 変更 | runtime のファイル（拡張子を省略） |
|---|---|
| ラムダのパターンと名前の混在 | `marked_force_range_fold_ref_tail_65536` |
| prelude と共有する参照の再公開 | `for_ref_tail_known_state_4096`、`for_ref_tail_residual_4000`、`range_fold_ref_tail_known_state_4096`、`state_ref_nondet_resume_shared_state` |
| list、result と整数演算 | `list_first_last`、`result_api`、`result_propagation` |
| 操作の再公開と Fold の method | `marked_force_nondet_materialized_tail_reentry`、`nondet_each_method_list` |
| 標準 struct、時刻の演算と表示 | `duration_units`、`instant_duration_core`、`instant_duration_debug`、`instant_display_rfc3339` |
| UTF-8 のバイト列とパス | `path_display` |

examples の `realm-band-cache/main.yu` は `use mod` を介して子ファイルを読み、実行結果は `42`。子の `math.yu` 自体を入口にした測定では `ModuleLoad` が残る。runtime の `Unsupported(UseDeclaration)` は35件から0件になった。import 後に別の失敗が出た入力は通過に含めていない。

## 参照と do

[§3c.7](../../../spec/03c-control.md) に沿い、旧式の束縛に特例を追加せず、[10件の移植版](../../../tests/yulang/regressions/runtime) を別途測定した。

- `do_binding_state_protocol` と `lambda_my_binder_state_protocol` は型検査と実行に成功し、出力はともに旧版の期待値と一致した。変更可能な状態を用意する側が参照を渡し、終了時の値を戻り値に明記する。
- `file_text_with_commit_do` と `file_text_with_commit_lambda_my` は `Unknown("std::io::file::file")`。ファイル操作を外し、コールバックに `"start"` を渡す検査では両方が `(("start", "start scoped"), "start scoped")` を返した。load、store、失敗時の動作は未検証。
- 関数内の `do` では、実行器と同じ構文木の位置を使って後続文の行を継続の矢印に付けた。後続文が `ask::get()` でも継続を捨てる関数では `() -> int`、呼ぶ関数では `() -> [ask] int` となる。

### バッファを使う移植版の追加計測

`9d449eec0` の604件に、旧 `update_effect` と `ref_update` を使った6件の移植版を追加した。元の600件の群別通過数と原因別件数に変化はない。移植版の成功は2/4から8/10になった。

- `ref_update_local_buffer_public`、`ref_str_mutating_methods_local`、`file_mock_public_ref_view_commit`、`file_mock_text_with_function_commit`、`file_mock_text_with_nondet_branch_buffers` は Y2 の標準出力・標準エラーと一致した。最後の例では継続の各分岐の状態が `"start A"` と `"start B"` になり、入れ子のタプルを保って収集できた。
- `file_mock_text_with_rollback_on_error` は Y2 の `known-gap` で、型検査失敗が登録されている。Y3 では `(result::err(edit_err::abort), "start")` となり、編集失敗時の変更が外側に残らなかった。出力一致の件数には含めない。
- 文字列の位置は Y2 の `main:crates/evidence-vm/src/runtime/text.rs` に合わせて拡張書記素クラスタ単位で数える。UTF-8 バイト数とは区別する。結合文字、複数の絵文字をつないだ1文字、部分一致しない区切り、置換を検査した。
- 文字列操作の移植版では値に `replace_once`、`trim`、`splice_raw` を適用し、結果を参照に代入した。旧版の参照用メソッドの互換性は検査対象外。

## 残る境界と検証

`bytes` の内部表現は非公開の `list int` で、入力には UTF-8 の各バイトを格納する。公開型にこの内部表現を出さない。任意の標準 struct を含む開いた関数の型表示、file と clock のホスト操作、一般のパラメーター付き act の推論は未完。effect 群の `for i in 0` を含む3件は、旧テストが先頭に補う `main:tests/yulang/support/fake_std/control_flow_io.yu` に依存する。標準の整数に Fold は追加していない。

`cargo fmt --all -- --check`、`cargo xtask check-graph`、`cargo check --workspace`、yu-core（syntax）と yu-playground の Clippy（警告をエラー扱い）が成功。両パッケージの `cargo test --all-features --lib --tests` は1,146件成功、失敗・無視ともに0件。Lean は変更していない。

```sh
cargo fmt --all -- --check
cargo xtask check-graph
cargo check --locked --offline --workspace -j3
cargo clippy --offline --locked -p yu-core -p yu-playground --features yu-core/syntax --lib --bins --tests --no-deps -j3 -- -D warnings
cargo test --locked --offline -p yu-core -p yu-playground --all-features --no-fail-fast --lib --tests -j2
```

## 型注釈のないエラー値

`error_display.yu` の `my unit_value = display_err::empty` は現在 `Unhandled` になる。確認用のコピーでこの束縛と `tuple_value` に `display_err int` を注釈すると、Y2 の出力 `("item: 7", "empty", "pair(3, x)")` と一致した。元の入力は失敗のまま集計した。[§5.7](../../../spec/05-effects.md) は期待型のある場合と effect の位置を区別している。期待型を持たない束縛については、値の構築を優先する案、使用箇所からの制約で選ぶ案、明示的な注釈を要求する案がある。Y2 の無注釈の例と `fail` の使い分けに合わせ、最初の案を推奨する。
