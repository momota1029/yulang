# 高階の引数と行伝播の照合

[前回の599例](2026-12-17-signed-callbacks.md) に続き、`7110caa92` と
`633143be0` の公開行を比較した。原稿の機能追加は含まない。
[統合設計の追補](../design/2026-12-15-unified-inference.md) と
[§10.3.4](../../spec/10-inference-core.md) に基づく。

## 反例

```yulang
act ask:
    our get: () -> int
our run(a:int,x:[_] _) = catch x:
    ask::get(), k -> run(a,k a)
    v -> v
our expose (f: _ -> [_] _) = run(30,f 0)
our read i = ask::get()
our g (x: _ -> [_] _) = x expose
our h q = q g
our user() = h (\a -> a (\b -> b read))
say (run(7,user()))
```

外側の handler が 7 を返す。以前の公開型は `user: () -> int` で、
修正後は `user: () -> [ask] int`。ラムダだけで同じ形を作った場合、
`q 0 0 expose` のように結果の関数をさらに呼んだ場合も
[回帰テスト](../../crates/yu-core/tests/script_rows/callback_routes.rs) で検査する。
`pass q = q 0` の外で初めて `expose` を渡す場合には行を足さない。

[生成器](2026-12-17-deep-callbacks.py) は `ask` と `log` の各許可を独立に変える。
4、6 個の入力は許可5通りの直積、8 個は全許可が二か所以上ある組と全段同じ組。
各々に名前付き関数とラムダを使う。期待値は許可集合の共通部分から求め、
実行結果と公開型を別々に検査する。この閉じた族では要求が必ず発生し、再開時に
同じ操作を繰り返すかどうかで結果が変わらないため、余分な親も失敗とする。

| 入力をたどる回数 | 件数 | 修正前の行の不足 | 修正後の行の不足 | 修正後の余分な親 | 実行値の相違（前後とも） |
|---|---:|---:|---:|---:|---:|
| 4 | 50 | 31 | 0 | 0 | 0 |
| 6 | 250 | 191 | 0 | 0 | 0 |
| 8 | 234 | 180 | 0 | 0 | 0 |
| 計 | 534 | 402 | 0 | 0 | 0 |

途中の版は暗黙の別名にも保護を付けてしまい、104 件で余分な親が残った。
別名に由来する新しい行の扱いを修正し、純粋な48件を含めて一致した。
前回の599件はすべて上界を満たし、228件で実測より広い。F3 の `[ask]` を含め、
同じ型から識別できない再開後の要求を実行結果だけで削らない。
以前の220件と、手元の衛生性の入力31本でも実行結果に差はなかった。

## Rust の観測に対する検査

テストビルドだけで、[行グラフの観測](../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/routes/observations.rs)
を [照合用スクリプト](../../lean/check-visibility.sh) に渡す。
包含辺を逆向きにした隣接表が元の辺集合に一致することを Rust で検査する。
出口の探索は実際の訪問列と出辺、転送を調べた宛先の転送元を記録する。
行の伝播では初回訪問順に行とキーの組を整数に変換し、未訪問の遷移先には
表の長さを割り当てる。その辺を通るべきだった場合は閉包の検査が失敗する。
可視集合は Rust の出力から読み、Lean が表から計算した集合と比較する。

- `lake build --wfail` 1,599 ジョブ、`lake env lean --trust=0 Audit.lean`、
  CI の14本の実行例が成功。追加した12定理の依存公理は
  `propext`、`Classical.choice`、`Quot.sound` の範囲内。
- 組み込みのテストから発行した等式203件が通過。出口17件、返却前の呼び出し3件、
  行伝播27件を含む。操作変換は `path_err` から `app_err` に移す入力も用いた。
  採否を反転、出口を削除、返却前の呼び出し判定を反転、拒否を許可に変更、
  可視集合を空に変更、変換先を削除した6件では、それぞれ Lean が等式を拒否した。
- 追加の入力は実行せずに再コンパイルして記録を検査する。534件、599件、220件、
  手元の31本の組ごとに Lean が成功。実行値の検査には別に CLI を使用した。

定理は与えたグラフや許可を前提とする。どの行を入力として選ぶか、対応する出口を
最終的にどの行へ登録するか、公開型が全経路を覆うかは一般には未証明。
初期重みが負でも途中で解除される経路に `visible_iff_capture` を適用していない。

## work/dots-main の統合

`805bad92f` までを含む。`main` とパッチが一致した先頭12コミットについては
その後の `main` の修正を維持した。分割代入の判断記録と保存用パッチ12本は原文を保持。
先頭3本の内容は `edad3b700`、`fe196961e`、`1b36a8ba7` に反映済み。
残る9本の実装を `c5c3ab148` から `3e2da23a6` で適用し、29件のテストを追加した。
対象は計算した積の弱い型、操作の一要素タプル、署名の括弧、修飾した操作の同一性、
無名レコードの応答、明示した戻り行、参照の初期化、字句スコープ、操作の再公開。
[必須項目の既定値](../questions/record-binding-required-default.md) は決定の記録のみ。

## 統合後の計測

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` 成功。
  `yu-core` は1,788件成功、失敗0件、無視12件。Playground は Wasm の11例とブラウザの26例が成功。
- 固定610件は312件成功、298件失敗。Unknown 128、InconsistentTypes 57、Syntax 43、
  Unsupported 38、UnboundRoleRow 8、その他24。前回から成功した入力の公開型はすべて同一。
  負例 `my_private_act_operation_unrelated.yu` は非公開操作を外部から参照する。
  以前の `Unsupported(BindingHeader)` が `Unknown("effect")` に変わった。いずれも拒否。
- [Y2 原文](../../tools/census/raw_runs.md) は fixture 置換を含む runtime 91/128 本が正常終了、
  標準出力一致72本、負例の診断一致24/28本。examples は正常終了29/34本、一致25本。
- [計測器](../../tools/census/runs.md) で `301c0cfdf` と `633143be0` の両方で
  型を表示できた193件の推論時間の合計は順に83.150 ms、74.297 ms。
  既存の Y2 計測値があり今回実行できた264件では、Y2 の build_poly と execute は
  74,224.400 ms と14,757.864 ms、Y3 の推論と実行は213.933 ms と99.871 ms。
  Y2 は過去の記録、今回の測定中は他のビルドも走っており、速度比の保証には使わない。

### 再検査

```sh
cargo test --config profile.test.package.yu-syntax.opt-level=1 --no-fail-fast --locked -p yu-core --all-features --lib --tests -- --test-threads=4
cargo build --locked --release -p yu-core --features syntax --bin yulang
for group in deep-callbacks signed-callbacks callback-crossings; do
  python3 "notes/verification/2026-12-17-$group.py" "${CARGO_TARGET_DIR:-target}/release/yulang" --lean
done
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

`--lean` は組み込みの入力も合わせて照合する。重複を除いてから検査するため、
入力群ごとの等式の件数は加算しない。新しい534件を CI と同じ debug ビルドで
検査した際は827件の等式を検査した。
既存の `check_collector_graphs` の生成物についても、参照する Fresh のモジュールを
ビルドして `lake env lean --trust=0 -DwarningAsError=true` で検査した。
