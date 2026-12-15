# 空の tuple とファイルを使う回帰テスト

2026-12-15。[前回の計測](clock.md) と同じコマンドで `b7d8ca85e` の通常の CLI を測った。Y2 の入力は `main` の `a58eefc31`。下表では `eebfdf690` からの変化を示す。公開型に省略のある成功を通過と分け、意図した拒否も最初の診断で数えた。移植版10件は原文と別に数えた。

| 群 | 入力 | 通過（前 → 後） | … | 最初の診断と件数 |
|---|---:|---:|---:|---|
| `main__examples` | 34 | 19 → 20 | 1 | Unsupported 8、Syntax 4、ModuleLoad 1 |
| `main__tests_yulang_regressions_diagnostics` | 54 | 6 → 6 | 1 | Unsupported 19、Unknown 11、Syntax 9、InconsistentTypes 5、Arity 3 |
| `main__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `main__tests_yulang_regressions_runtime` | 128 | 42 → 42 | 0 | Unknown 51、Unsupported 19、InconsistentTypes 10、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `main__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |
| `migrated__tests_yulang_regressions_runtime` | 10 | 8 → 8 | 0 | Unknown 2 |
| `playground` | 11 | 8 → 8 | 0 | InconsistentTypes 2、Arity 1 |
| `spec` | 169 | 46 → 46 | 1 | Unknown 52、Syntax 32、Unsupported 32、BeforeInitialization 2、InconsistentTypes 2、ModuleLoad 1、Unhandled 1 |
| `stripped__examples` | 34 | 18 → 19 | 1 | Unsupported 8、Syntax 4、Unknown 1、ModuleLoad 1 |
| `stripped__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `stripped__tests_yulang_regressions_runtime` | 128 | 41 → 41 | 0 | Unknown 52、Unsupported 19、InconsistentTypes 10、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `stripped__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |

## `unit` と型の失敗

- 以前の `f54875c01` からの累計で、成功したファイルは原文の examples で3件、runtime で4件、stripped でもそれぞれ3件と4件増えた。610入力を比較し、以前成功していたものの失敗、公開型の出力の変化はいずれも0件だった。
- [§4.1](../../../spec/04-types.md) の `unit` と `()` を同じ空の tuple とした。旧 `state_handler_escape_repro.yu` は原文の `local_only()` で `"a"` を返す。入口だけを `use_escaped_handler()` に差し替えた別の検査では、対応する handler の外への可変参照の持ち出しが [§3c](../../../spec/03c-control.md) に沿って `UnhandledReference` になった。
- `subtype_fallthrough_con_to_fun.yu` と `subtype_fallthrough_record_to_fun.yu` では `int -> unit` を解決し、整数とレコードを渡した位置で `InconsistentTypes` となった。Y2 と拒否の理由は一致するが、期待された形と実際の形を説明する診断文の一致は未達。通過には含めていない。

## 一時ファイルを使う27件の追加調査

上の原文集計は変更していない。`main:tests/yulang/cases.toml` の `temp_files` を持つ27件について、`main:crates/yulang/src/contract.rs` に従いケースごとの一時ディレクトリにファイルやディレクトリを用意した。欠けている設定のパスは作成せず、指定どおり `{{file}}` 等を `(std::text::path::of_bytes (std::text::str::to_bytes "…"))`、`as_str` の場合は文字列に置き換えて `check --types` を実行した。

原文では24件が `Unknown`、3件が `Unsupported(PathTail)`。置換後は26件が `Unsupported(PathTail)` で、最初に止まった名前は `::text` 9件、`::text_with` 5件、`::meta` 4件、`::load` と `::wrap` 各2件、`::write_text`、`::read_at`、`::ambient_get`、`::ambient_set` 各1件だった。残る1件は `std::text::config::load` の `Unknown("load")`。ファイル操作の実行や書き込み後の内容は検証していない。

## 検証

整形、依存グラフ、workspace の型検査、Clippy、`yu-core` と `yu-playground` の全 feature のライブラリ・テスト計1,152件が成功した。[時計とエラー](clock.md) のホスト指定を含めた実行検査も再度通った。既存のテスト期待値は変更していない。新しい Lean の断片は追加していない。
