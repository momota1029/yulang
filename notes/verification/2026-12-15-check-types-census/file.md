# ファイル操作と enum の型引数の推論

2026-12-15。Y2 の入力は `main` の `a58eefc31`。前回の [unit](unit.md) と同じ 610 入力を `301c0cfdf` と `c8cf47678` の通常の CLI で比較した。

```sh
cargo build --locked --offline -p yu-core --features syntax --bin yulang
python3 tools/census/check_types_census.py target/yu-play-check/file-census/verified --bin target/debug/yulang --migrated
```

通過は `check --types` が成功し、公開型に `…` がない入力の数。拒否が仕様に沿うかどうかは別に調べる。原文、コメントを除いた版、移植版は同じプログラムを含むので合算しない。

| 群 | 入力 | 通過（前 → 後） | … | 最初の診断と件数 |
|---|---:|---:|---:|---|
| `main__examples` | 34 | 20 → 20 | 1 | Unsupported 6、Syntax 4、InconsistentTypes 1、Unknown 1、ModuleLoad 1 |
| `main__tests_yulang_regressions_diagnostics` | 54 | 6 → 6 | 1 | Unsupported 19、Unknown 11、Syntax 9、InconsistentTypes 5、Arity 3 |
| `main__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `main__tests_yulang_regressions_runtime` | 128 | 42 → 51 | 0 | Unknown 50、InconsistentTypes 12、Unsupported 9、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `main__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |
| `migrated__tests_yulang_regressions_runtime` | 10 | 8 → 10 | 0 | なし |
| `playground` | 11 | 8 → 8 | 0 | InconsistentTypes 2、Arity 1 |
| `spec` | 169 | 46 → 46 | 1 | Unknown 52、Syntax 32、Unsupported 32、BeforeInitialization 2、InconsistentTypes 2、ModuleLoad 1、Unhandled 1 |
| `stripped__examples` | 34 | 19 → 19 | 1 | Unsupported 6、Syntax 4、Unknown 2、InconsistentTypes 1、ModuleLoad 1 |
| `stripped__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `stripped__tests_yulang_regressions_runtime` | 128 | 41 → 50 | 0 | Unknown 51、InconsistentTypes 12、Unsupported 9、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `stripped__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |

## 実行結果

- 前回成功していた入力の失敗と公開型の変化はいずれも 0 件。新たに通った原文 9 件と移植版 2 件は `main:tests/yulang/cases.toml` のホスト指定に従い、終了の成否、標準出力、指定された標準エラーの条件がすべて一致した。読み書きのモック、ホストの不在、無効なパス、`text_with` の成功、失敗と複数回の再開を含む。
- [前回の手順](unit.md) で一時ファイルを用意する 27 件は別集計。型検査に通った 7 件を専用の一時ディレクトリで実行した。`file_native_protocol_typed_failures` と `file_native_helper_typed_failures`、`file_text_with_native_` に続く `commit`、`rollback_on_error`、`undet_last_write_wins`、`nested_cross_file`、`nested_state_var` の出力と、指定されたファイルの最終内容が一致した。残る 20 件の最初の失敗は `Unknown` が `text` 10 件、`meta` 5 件、`load`、`read_at`、`ambient_get`、`ambient_set` 各 1 件と `Unsupported(PatternMlApplicationTail)` 1 件。
- [file.yu](../../../lib/std/io/file.yu) には `io_err`、`file::load`、`file::store`、`read_text`、`write_text`、`text_with` がある。操作に対する `result` の構築は VM とユーザーの継続で同じレイアウトを使う。ネイティブのファイル操作は要求が末端に届いたときにだけ行う。メタデータ、常駐する参照、範囲読み書きはこの実装に含めていない。

## 検査経路による差

```yulang
our f r = case r: result::ok x -> x, result::err err -> 0
```

- `45bf2a63c` ではこの関数だけだと `…` となり、無関係な `our apply g x = g x` と共に検査すると束縛名によっても結果が変わった。さらに末尾の `0` を `1 + true` にしたソースは `301c0cfdf` と `45bf2a63c` で、束縛名が `e` なら拒否し、`err` なら未使用のときに受理した。従って通過数だけでは未検査の腕を検出できない。
- [回帰テスト](../../../crates/yu-core/tests/script_order.rs) では、無関係な関数の有無、束縛名、呼び出しの有無と選択する腕を変えて、誤りを含む定義を拒否することを調べた。上の正しい関数はどちらのコンパイラでも `result 'a any -> ('a | int)`。入力側の判別と [enum の一般化](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/nominal.rs) を共通化した。診断が指す範囲と原因名はまだ異なる。
- [入口](../../../crates/yu-core/src/effect/nominal/syntax/script.rs) は依然として先に `ordered_program` を試す。すべての構文を一つの制約生成器に通す作業は未完。Lean の断片は追加していない。

## 検証

整形、依存グラフ、workspace の型検査、Clippy、`yu-core` と `yu-playground` の全 feature のライブラリとテスト計 1,160 件が成功した。既存のテスト期待値は変更していない。
