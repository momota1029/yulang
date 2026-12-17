# 型の入力位置から辞書を選ぶ経路と、式からの命令生成

比較元は `0c92881df1`。計測した実装は `9823beacbe`。
その後の `65f6f39a07` は検査の入力と照合数の更新、`3cd522a77c` は Lean の監査入口である。

## 結論と境界

| 問い | 一般に示したこと | 残る前提 |
|---|---|---|
| 共有入力の制約をどこで待つか | [符号付き経路](../../../lean/UPPER.md) による集合と、重複する根、循環、疎な集合から配列への切り替えを持つ探索が一致する | 元のグラフの抽出。報告順に依存する利用箇所は従来の探索を使用 |
| 弱い入力から何を選ぶか | [既定値と直積](../../../lean/DISPATCH.md) の両経路を考慮し、共有する入力自身に届いた下限を使う。末尾の式をまとめて調べても実行と最初の失敗の順を保つ | 所有者とスロットの対応。検査の独立性。探索と辞書の間の配線 |
| 通常の VM がどの式を実行するか | [解決済みスカラー式](../../../lean/INSTRUCTIONS.md) と生成した命令の対応。局所変数、モジュールのセル、再帰、公開入力の全値、検査を通るスクリプトの任意の長さの実行 | 式を得るまでの名前解決と型推論。入力に応じた命令選択と初期化の検査の成功 |
| 同じ許可を何度も通るとき何が必要か | [履歴が残る場合の一致](../../../lean/Yulang/WindowScriptSend.lean) と、[許可だけから復元できない反例](../../../lean/Yulang/WindowScriptOffers.lean) | 任意の符号付き初期重みは照合で補った条件。通常の送出処理で全履歴の保持は保証していない |

[§6 の定理](../../../lean/ASSURANCE.md) は引き続き解決済みの核を対象とする。
今回の各証明が一つの Rust ソース全体に適用できるという主張は残る。
[辞書の回帰](../../../crates/yu-core/tests/script_rows/products/positions.rs) では、
同じ束縛を省略と明示の両方で呼ぶ場合と、別の束縛を作った場合を分けた。
二つの `.debug` の順を変えても、合流した結果の `1` だけでは元の入力を決めない。

## 探索の時間

[測定値](walk.tsv) の単位は ns。直前の集合だけを使う版と今回の切り替える版を別々に測った。
各測定で従来からある `interface` も併走させた。鎖の長さ 2,048 の場合を µs で示す。

| 条件 | 従来の探索 1回目 | 集合だけ | 従来の探索 2回目 | 集合と配列 |
|---|---:|---:|---:|---:|
| 積の下限なし | 99.564 | 90.099 | 98.112 | 24.319 |
| 全点から同じ積へ | 76,597.197 | 212.265 | 80,079.433 | 47.918 |
| 起点は一つ | 76.950 | 91.592 | 77.732 | 21.640 |

[計測コード](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/upper_probe/weak/positions.rs)
の `shared_cones` で、比較と並べ替えは計測外にした。7標本の中央値。
全点から同じ積へ向かう従来の探索は1回、他は50回の平均を1標本とした。

```sh
YULANG_EXPOSURE_TIMINGS=1 taskset -c 10,12,14,16,18 cargo test --release --locked \
  -p yu-core --features syntax --lib -- shared_cones --nocapture
```

## 固定集合と処理全体の時間

[原文](../../../tools/census/raw_runs.md) の runtime 128 件は型検査成功 102、実行 91、
出力一致 72、診断一致 24/28。Y2 の試験が本来行う置換を含み、移植版は数えていない。
examples 34 件は型検査成功 29、実行 29、出力一致 25。
[固定 610 件](../../../tools/census/runs.md) は成功 312、公開型の欠落 0、失敗 298。
前回の各判定と [診断の内訳](../2026-12-18-interface/README.md) に変化はなかった。

[計測器](../../../tools/census/inference_time/) を CPU 10 に固定し、2回測った。単位は ms。
他のビルドと同時に実行しており、処理系全体の高速化を主張できる精度ではない。

| 対象 | 1回目 | 2回目 |
|---|---:|---:|
| 両方で型を得た 193 件の推論、基準 `301c0cfdf` | 188.091 | 146.998 |
| 同じ 193 件の推論、今回 | 187.459 | 149.486 |
| 今回成功した 312 件の推論 | 587.849 | 477.914 |
| Y2 記録と比較できる 264 件の推論 | 524.180 | 427.152 |
| 同じ 264 件の実行 | 148.876 | 126.451 |

[別環境の Y2 の記録](../2026-12-15-check-types-census/dictionary-products/outcomes.csv)
は `build_poly` が 74,224.4 ms、`execute` が 14,757.864 ms。
測定の工程が異なるため参考値である。

## 実施した検査

- ルートで `cargo fmt --check`、`cargo xtask check-graph`、
  `cargo check --workspace --locked` を実行した。
  `cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --lib --tests`
  は 1,946 件成功、失敗 0、除外 12。
- 初回の並列実行では入力待ちの記録が空になり、照合用のテストが失敗した。
  共有 prelude のキャッシュが既に埋まっていれば、ライブラリ内の推論は省かれる。
  [検査で独立の prelude を使い](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/upper_probe/sparse.rs)、
  直積、リスト要素と callback の例を加えてから全件を再実行した。
- [Playground](../../../web/playground/) は Wasm 11 例、ブラウザー 26 例が成功。
  [再開](../2026-12-18-resumptions/run.py) 592 対と
  [条件分岐](../2026-12-17-conditional-rows.py) 144 本、2,812 呼び出しも検査した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [CI](../../../.github/workflows/lean.yml) の実行例・出力器 24 本を検査した。
  Yulang 141,068 宣言、SpecExamples 41 宣言の公理監査が成功した。
  追加の `#print axioms` 140 件は `propext`、`Classical.choice`、`Quot.sound` の範囲に収まった。

| Rust と Lean の照合 | 受理した記録 | 意図的に壊して拒否した記録 |
|---|---:|---:|
| [入力位置と待ち集合](../../../lean/check-upper.sh) | 94 | 13 |
| [辞書と関連出力](../../../lean/check-outputs.sh) | 190 | 172 |
| [解決済みの式と命令](../../../lean/check-jump.sh) | 15 命令表、47 評価 | 37 |
| [命令の順序](../../../lean/check-bytecode.sh) | 19 | 38 |

別に [可視性](../../../lean/check-visibility.sh) の異なる記録 1,825 件を検査した。
これらの件数は照合した入力の数。定理の量化の範囲とは分けて読む。
