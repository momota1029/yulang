# 合流した関数の入力はどの適用で評価されるか

対象は `e2eeb8603` まで。仕様は [§3b.3](../../spec/03b-patterns.md)、
[§5.5c](../../spec/05-effects.md)、証明の範囲は[統合設計 §6 の追補](../design/2026-12-15-unified-inference.md)を参照。

## 行の欠落を検出する例

```yulang
act ask:
    our get: () -> int
my take(x:[ask] _) = catch x:
    ask::get(), k -> take (k 9)
    v -> v
my later(x:[_] _) y = x
my alt(x:[_] _) y = x + 1
my source x = ask::get()
our run b f g (h: _ -> [_] _) x = (if b: f else: g) (h x)
our check b = run b later alt source 0
our invoke (b): [] int = (take (check b)) 42
```

`ae5b372eb` は `check` に `bool -> [ask] any -> int` を与え、純粋な `invoke` を許した。
しかし `take` が捕まえられるのは関数を取り出すまでで、実際にはその後の `42` への適用で
`ask` が発生する。修正後の `check` は `bool -> any -> [ask] int`。
`invoke` の注釈を拒否し、注釈を外して外側で `27` を返すと、両経路の結果は `27` と `28` になる。

[回帰](../../crates/yu-core/tests/script_rows/stage_choices.rs)は同じ要求が即時と後段の両方に
現れる場合も検査する。既定値から来る関数については入力を評価しうるとする。
指定値と既定値の両方が引数を捨てる場合にも、既存の `joined_callbacks` の `[ask]` を保った。
[F3](2026-12-17-hygiene-correspondence.md) の浅い再開の上界も変更していない。

## 二つの検査

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
python3 notes/verification/2026-12-17-conditional-rows.py target/release/yulang --lean
```

1. [生成器](2026-12-17-conditional-rows.py)は、式の入れ子と許可から各 `checkN` の行と
   実行値を独立に計算する。144ファイルの2,812件で `ae5b372eb` は型の差128件、値の差0件。
   修正後は両方0件。この集合での差は過大評価で、上の過小評価は別の回帰で検査する。
2. [収集器](../../lean/check-visibility.sh)はコンパイラの表と境界の観測を Lean に渡す。
   CI では `--lean even`、`--lean odd` の双方で全件の CLI を検査し、Lean に渡す入力だけを
   順に72本ずつに分ける。呼び出しや行の表が出なかった場合も入力の母数に含めた。

| 入力 | 全数 | 通常適用 | 伝播 | 行の射影 | 消費先を分岐 | 消費で区切る計画 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [前回の高階関数群](2026-12-17-graph-replay.md) | 1,514 | 1,514 | 1,513 | 1,511 | 0 | 4 |
| 固定集合の成功分 | 312 | 232 | 199 | 180 | 0 | 10 |
| 今回の生成器 | 144 | 144 | 144 | 144 | 16 | 140 |

組み込みの例と最初の二群で9,946件、組み込みの例と追加群で7,210件、全体の重複を除くと
15,991件の等式を検査した。取り込み前に照合した等式のうち同じ定義、同じ入力・出力のものは
その結果を使い、異なる149件を改めて Lean のカーネルで検査した。
[負例](../../lean/RunPlanReplay.lean)では、分岐や経路の欠落などを意図的に与える。
受理された表についての定理と検査したソースの本数は別の指標である。
ソースから生成される表の完全性や §6 全体の安全性をこれらの数値から結論できない。

## 回帰と計測

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
  全機能の `yu-core` のライブラリとテストが成功（1,807件成功、12件無視、`yu-syntax` は最適化水準1）。
  Playground は Wasm 11例、ブラウザ26例が成功。
- `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例14本が成功。
  追加した142件の公理監査は `propext`、`Quot.sound`、`Classical.choice` の範囲内。
- 固定610件は312件成功、298件失敗。Unknown 128、InconsistentTypes 57、Syntax 43、
  Unsupported 38、UnboundRoleRow 8、その他24。実行ディレクトリ名を除き、
  `ae5b372eb` での前回測定と診断・公開型が全件一致した。
- [Y2 原文](../../tools/census/raw_runs.md)は fixture の置換を含む runtime 91/128本が正常終了、
  標準出力一致72本、負例の診断一致24/28本。examples は正常終了29/34本、標準出力一致25本。
- [計測器](../../tools/census/runs.md)で `301c0cfdf` と今回の両方で型を表示できた193件の
  推論時間合計は56.877 ms と51.928 ms。Y2 の測定があり今回実行できた264件では
  過去の Y2 の build_poly と execute が74,224.400 ms と14,757.864 ms、
  今回の Y3 の推論と実行が157.414 ms と88.863 ms。
  同時に Lean の検査を動かしたときは193件で190.977 ms と181.533 ms だった。
  負荷や計測時期が異なるので速度比の根拠にはしない。
