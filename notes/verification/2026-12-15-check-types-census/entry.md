# 標準モジュールの名前解決と文字列の型推論

2026-12-15。Y2 の入力は `main` の `a58eefc31`、Y3 の比較元は `682bab7f0`、変更後は `b7814b881`。
[計測方針 §5](../../plan/2026-12-15-check-types-census-and-direction.md) に従い、同じ600件を `yulang check --types` で比較した。
[当初の計測](summary.md) と比較元には差があるため、以下の差分の基準はすべて `682bab7f0` とする。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
python3 tools/census/check_types_census.py /tmp/yu-census --bin target/debug/yulang
```

## 通過件数と最初の失敗

「通過」は公開型の表示に `…` がない成功、「…」はそれを含む成功。公開宣言のないファイルも前者に入る。
失敗の列には変更後の最初の診断だけを数える。意図的なエラーも含む。

| 群 | 入力 | 通過（前 → 後） | … | 最初の診断と件数 |
|---|---:|---:|---:|---|
| `main__examples` | 34 | 16 → 16 | 1 | Unsupported 8、Unknown 4、Syntax 4、ModuleLoad 1 |
| `main__tests_yulang_regressions_diagnostics` | 54 | 6 → 6 | 1 | Unsupported 19、Unknown 11、Syntax 9、InconsistentTypes 5、Arity 3 |
| `main__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `main__tests_yulang_regressions_runtime` | 128 | 17 → 23 | 0 | Unsupported 60、Unknown 30、InconsistentTypes 8、Syntax 4、Unhandled 2、NonExhaustiveCase 1 |
| `main__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |
| `playground` | 11 | 8 → 8 | 0 | InconsistentTypes 2、Arity 1 |
| `spec` | 169 | 44 → 46 | 1 | Unknown 50、Unsupported 34、Syntax 32、BeforeInitialization 2、InconsistentTypes 2、ModuleLoad 1、Unhandled 1 |
| `stripped__examples` | 34 | 16 → 16 | 1 | Unsupported 7、Unknown 5、Syntax 4、ModuleLoad 1 |
| `stripped__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `stripped__tests_yulang_regressions_runtime` | 128 | 24 → 27 | 0 | Unknown 59、Unsupported 26、InconsistentTypes 9、Syntax 4、Unhandled 2、NonExhaustiveCase 1 |
| `stripped__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |

既存の成功例はすべて通過し、標準出力の型表示にも差はなかった。新たな成功は11件で、Y2 の元ファイル6件、行を除いた版3件、仕様例2件。

表は変更前後とも通常の dev ビルドで測定した。`CARGO_PROFILE_DEV_DEBUG=0` でも通過件数は同じだが、変更前後とも3ファイルとその stripped 版で最初の診断に差が出る。
`yumark_value_model_poc2.yu` は通常ビルドで `Syntax`、デバッグ情報を省くと `Unsupported(TypeExpression)` となる。
`yumark_static_vocab_poc.yu` と `file_text_mock_ambient_typed_not_found.yu` は `Syntax` の範囲が異なる。
[パーサーの深さ判定](../../../crates/yu-syntax/src/nesting.rs) はネイティブスタックの使用量を参照する。今回、パーサーと上限は変更していない。

## 新たに型が付いた Y2 の元ファイル

6件とも `yulang run --print-roots` を実行し、`main:tests/yulang/cases.toml` と照合した。

| ファイル | 直前の失敗 | Y3 の実行結果 |
|---|---|---|
| `marked_force_for_no_ref_tail_65536.yu` | `use std::prelude::*` | `()` |
| `marked_force_for_ref_tail_65536.yu` | 同上 | `2147516416` |
| `console_mock_out_handler.yu` | 修飾した操作のパターン | `("done", "hi")`。ホストへの出力なし |
| `console_unsupported_host.yu` | 修飾した操作の呼び出し | 通常ホストでは `hi` を出力。Y2 のホスト無効時の診断は未検証 |
| `record_field_named_like_str_method.yu` | `use std::text::str::*` | `("record-field", true)` |
| `str_method_local_binding.yu` | `InconsistentTypes` | `(opt::just 8080, ("key", "value"), "alpha")`。Y2 は `opt::just(8080)` と表示 |

## 未達の箇所

- runtime の `Unsupported(UseDeclaration)` は39件から35件に減った。残りの内訳は `std::control::var` 31件、`std::data::result` 2件、`std::data::range` 1件、`pub use std::data::result::result::*` 1件。
- examples の doc コメントで止まった3件は、`std::control::var` 1件と `PathTail` 2件に変わった。runtime の `clock` と `file` の4件では、操作のパターンを読めても親の名前が引けない。これらは通過に数えていない。
- runtime で Y2 が `kind = "check"` かつ `expect_success = false` とした3件は Y3 でも拒否された。下表の位置は元ファイル上のバイト範囲にそろえた。

| ファイル | Y2 の期待診断とバイト範囲 | Y3 の診断とバイト範囲 |
|---|---|---|
| `not_callable_error.yu` | `yulang.unsatisfied-subtype` 9..11 | `InconsistentTypes` 9..10 |
| `unresolved_method_error.yu` | `yulang.unresolved-method` 10..14 | `Unsupported(FieldTail)` 9..14 |
| `ambiguous_method_error.yu` | `yulang.ambiguous-method` 97..100 | `Unsupported(TypeExpression)` 5..9 |

## 追加照合（2026-12-15）

計測ツール `58f7f414f` で、Y2 の各群の下に元のディレクトリ構成を保ち、子ファイルの診断には子のソースを使うようにした。
同じ CLI で上記の計測を再実行した。600件すべてで入力内容、終了コード、通過区分、型表示、最初の原因と抜粋は前表と一致した。
`examples/realm-band-cache/main.yu` は元の配置でも `Unknown("math")` で止まる。`math.yu` 単体を入口にしたときの `ModuleLoad` は別の検査である。

### Y2 が期待する失敗の段階

`main:tests/yulang/cases.toml` の同じ入力を使う複数の case はファイル単位でまとめた。
`check` と `run` で共にコンパイルエラーを要求する3件は `check` の行に含めた。
`run` の成功を求めるファイルの中には別の case で公開型も検査するものがある。
表の通過は Y3 の `check --types` の結果に限る。

| runtime 128件の内訳 | 件数 | 通過 | 最初の診断 |
|---|---:|---:|---|
| Y2 で実行成功を期待 | 100 | 21 | Unsupported 44、Unknown 27、Syntax 4、InconsistentTypes 3、Unhandled 1 |
| Y2 で実行時またはテスト実行時の失敗を期待 | 13 | 2 | Unsupported 9、NonExhaustiveCase 1、Unhandled 1 |
| Y2 の check で拒否を期待 | 3 | 0 | Unsupported 2、InconsistentTypes 1 |
| Y2 の run でコンパイルエラーを期待（上記3件を除く） | 11 | 0 | Unsupported 4、InconsistentTypes 4、Unknown 3 |
| Y2 の known-gap | 1 | 0 | Unsupported 1 |

実行時の失敗を期待する13件のうち、型検査を通ったのは `console_unsupported_host.yu` と `test_runner_captured_output.yu`。
後者を Y3 の `test` で実行すると `assertion failed` で終了するが、成功したテストの出力も流れ、Y2 の集計と出力の分離を満たさない。
`pattern_mismatch_error.yu` と `unhandled_nondet_effect_error.yu` は Y3 では実行前に拒否された。失敗する段階に差がある。

### 診断位置の照合

Y2 の `std = "repo"` は、`use std::prelude::*` と `mod std;` を改行付きで入力の前に挿入する。
`main:crates/yulang/src/source/mod.rs` の `IMPLICIT_STD_SOURCE_PREFIX_LEN` と
`main:crates/yulang/src/source/std_sources.rs` の `source_with_implicit_std_prelude` に従い、
期待範囲の両端から29バイトを引いた。`std = "none"` では補正しない。
たとえば `unresolved_method_error.yu` の元の期待値 `39..43` は `show` の範囲 `10..14` に対応し、Y3 の `9..14` は直前のドットを含む。

runtime と diagnostics の `kind = "check"` かつ失敗を要求する52 case は49ファイルに対応した。
Y3 は44ファイルを拒否し、うち40件は先頭の診断範囲が異なった。
範囲が一致した4件は `unresolved_value_name.yu`、`rule_lazy_quantifier.yu`、`trailing_operator.yu`、`missing_index_argument.yu`。
Y3 の CLI は Y2 の診断コードや関連箇所を出力しないため、これらも診断全体の一致には数えていない。

- Y3 が受理した5件は `top_level_mutable_binding.yu`、`derive_unresolved_role.yu`、`derive_unsupported_role.yu`、`derive_unsatisfied_field.yu`、`derive_unknown_via_field.yu`。
- このほか diagnostics の `error_auto_up_no_from.yu` は Y2 の `run` でコンパイルエラーを期待する。Y3 は `check --types` も `run --print-roots` も成功し、実行結果は `run roots []`。未使用関数の `[io_err]` 注釈と具体的な `fs_err` の関係は [T3](../../../spec/traps.md) の検査対象となる。
- effect の `record_spread_whole_public_signature.yu` は通過するが、`whole` の Y3 の表示は `{a: 'a} -> {a: 'a}`。Y2 の `('a & {a: 'b}) -> 'a | {a: 'b, ..never}` と異なる。公開型の同値性は未確認。

### 参照の import の切り分け

runtime の `use std::control::var::*` で止まった31件について、別のコピーでその宣言のバイト範囲だけを空白にした。
他の import やコメントを残した。元の入力の通過数には含めない。

- 4件が型検査を通り、`run --print-roots` の標準出力と標準エラーが Y2 の期待値に一致した。対象は `for_ref_tail_known_state_4096`、`for_ref_tail_residual_4000`、`range_fold_ref_tail_known_state_4096`、`state_ref_nondet_resume_shared_state`。
- 次の診断は `Unknown("file")` 10件、`Unknown("std::io::file::file")` 8件、`Unknown("file_a")` 1件、`Unknown("ref")` 5件、`Unknown("path")` 1件、`InconsistentTypes` 1件、`Unsupported(UseDeclaration)` 1件。最後は `std::data::range` の import。
