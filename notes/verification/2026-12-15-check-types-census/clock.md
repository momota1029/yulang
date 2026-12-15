# エラー値の束縛と標準の時計

2026-12-15。[計測方針 §5](../../plan/2026-12-15-check-types-census-and-direction.md) に従い、[前回](libraries.md) の `f54875c01` と `eebfdf690` を比較した。Y2 の入力は `main` の `a58eefc31`。計測には `yulang3` 上でビルドした通常の CLI を使用した。

```sh
cargo build --locked --offline -p yu-core --features syntax --bin yulang
python3 tools/census/check_types_census.py /tmp/yu-census --bin target/debug/yulang --migrated
```

## ファイル単位の結果

「通過」は `check --types` に成功し、公開型に `…` がないファイル数。公開宣言がない入力も含む。省略を含む成功は別の列に置いた。失敗には意図した拒否も含まれ、最初の診断で集計した。

| 群 | 入力 | 通過（前 → 後） | … | 最初の診断と件数 |
|---|---:|---:|---:|---|
| `main__examples` | 34 | 17 → 19 | 1 | Unsupported 9、Syntax 4、ModuleLoad 1 |
| `main__tests_yulang_regressions_diagnostics` | 54 | 6 → 6 | 1 | Unsupported 19、Unknown 11、Syntax 9、InconsistentTypes 5、Arity 3 |
| `main__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `main__tests_yulang_regressions_runtime` | 128 | 38 → 42 | 0 | Unknown 51、Unsupported 21、InconsistentTypes 8、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `main__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |
| `migrated__tests_yulang_regressions_runtime` | 10 | 8 → 8 | 0 | Unknown 2 |
| `playground` | 11 | 8 → 8 | 0 | InconsistentTypes 2、Arity 1 |
| `spec` | 169 | 46 → 46 | 1 | Unknown 52、Syntax 32、Unsupported 32、BeforeInitialization 2、InconsistentTypes 2、ModuleLoad 1、Unhandled 1 |
| `stripped__examples` | 34 | 16 → 18 | 1 | Unsupported 9、Syntax 4、Unknown 1、ModuleLoad 1 |
| `stripped__tests_yulang_regressions_effect` | 13 | 2 → 2 | 3 | Unsupported 3、InconsistentTypes 3、Unknown 2 |
| `stripped__tests_yulang_regressions_runtime` | 128 | 37 → 41 | 0 | Unknown 52、Unsupported 21、InconsistentTypes 8、Syntax 4、NonExhaustiveCase 1、Unhandled 1 |
| `stripped__tests_yulang_yulang-adversarial-corpus` | 8 | 1 → 1 | 0 | Unsupported 4、Unhandled 1、BeforeInitialization 1、InconsistentTypes 1 |

元の600件と移植版10件の入力を照合した。前回成功した入力での失敗への変化、公開型出力の変化はともに0件。例の `Unknown` は3件減ったが、1件は後段の `Unsupported` に進んだため通過には含めていない。

## 実行と型

- [§5.7](../../../spec/05-effects.md) に従う `18c83ac15` で、`error_display.yu` の出力は `("item: 7", "empty", "pair(3, x)")` となった。この時点の runtime 通過は原文39件、stripped 38件。無注釈の `my e = E::empty` について、`E::wrap: e` は `ok`、`E::wrap: fail e` と `E::wrap: E::empty` は `err` を返した。payload の評価が起こす effect は残る。
- [§8.5](../../../spec/08-errors-std.md) の時計は [time.yu](../../../lib/std/time.yu) で宣言する。`clock_effect_direct_repro.yu` と `clock_effect_field_repro.yu` を実行し、接頭辞と UTC の時刻表記を検査した。いずれも固定値との比較は行っていない。
- `main:tests/yulang/cases.toml` のホスト指定と期待値に従い、`error_display`、`clock_now_native`、`clock_mock_now_handler`、`clock_now_unsupported_host`、`console_unsupported_host` の5件で終了の成否、標準出力と標準エラーを検査した。後ろ2件の診断は指定された部分文字列で照合した。時計のないホストでもモックでの再開は `123` を返した。
- 時計を読む関数を格納するだけでは時刻を取得しない。フィールドの型が純粋なら格納を拒否し、呼び出すときは実際の handler が要求を受ける。1度の shallow な再開で2回目の要求は外に届く。整数や `duration` による `instant` の代用は拒否した。

## 検証範囲

`cargo fmt --all -- --check`、`cargo xtask check-graph`、`cargo check --locked --offline --workspace`、`yu-core` と `yu-playground` の Clippy（syntax 有効、警告をエラー化）、両パッケージの `--all-features --lib --tests`（1,151件）が通った。既存の期待値は変更していない。

新たに扱うホストの応答は単一のスカラーを持つ閉じた構造体で、関数フィールドは推論済みの関数と単項の矢印を対象とする。任意の高階フィールドや file のホスト操作には未対応。Wasm での実行と Lean の証明の検証は行っていない。全入力の分類は継続中。
