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
- runtime で Y2 が `kind = "check"` かつ `expect_success = false` とした3件は Y3 でも拒否された。下表のとおり診断の一致は未達。Y2 の実行時エラーを期待する全ファイルと diagnostics 群の文言・範囲の照合は未完了。

| ファイル | Y2 の期待診断とバイト範囲 | Y3 の診断とバイト範囲 |
|---|---|---|
| `not_callable_error.yu` | `yulang.unsatisfied-subtype` 9..11 | `InconsistentTypes` 9..10 |
| `unresolved_method_error.yu` | `yulang.unresolved-method` 39..43 | `Unsupported(FieldTail)` 9..14 |
| `ambiguous_method_error.yu` | `yulang.ambiguous-method` 97..100 | `Unsupported(TypeExpression)` 5..9 |
