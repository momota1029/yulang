# Yumark の行内列の検証

対象は [行内列の設計](../design/yumark-typesetting.md#行内列の二等分と描画) と
[通常の Y3 による例](../../examples/yumark_inline_tree.yu)。基点は `b681a777d`。

## 構造と実行

- `cd lean` の後、`lake build --wfail` と `lake env lean --trust=0 Audit.lean` が成功。
  `InlineTree` の監査対象が使う公理は `propext`、`Classical.choice`、`Quot.sound` の範囲。
  `sound` に渡すクライアントの本体は別入力である。ソースからの変換は証明の対象外。
- `cargo test -p yu-core --features syntax --test script_rows --test script_poly --test scripts --test script_list_view -- --test-threads=3` が成功。
  新しい [5 件](../../crates/yu-core/tests/script_rows/inline_tree.rs) は左右の結合順、単独の要素、
  中断と再開、辞書と行の不一致、走査の回数と深さを検査する。
  10 万葉なら訪問回数は 199,999 回、根から最深の葉までの辺の数は 17。
  これは引用の解析や型検査を含まない。
- 5 葉の例で、デバッグ版テストのスレッドがコンパイル中にスタックを使い切った。
  バックトレースでは `Driver::expr` が括弧のたびに子を再帰処理し、イテレータのフレームも
  残っていた。単なる括弧と ML 形式の引数をループで外し、組の要素は左から処理するよう変更。
  元のスレッド設定で再検査した。コンパイラの再帰一般に対する上限は示していない。
- `cargo test -p yu-syntax --lib valid_corpus_cst_matches_phase_1_fingerprints` が成功。
  [§6.3](../../spec/06-roles.md) の `Read` と [Yumark](../../spec/yumark.md) の関連行つき
  `RenderInline` の二つの新しいソースを指紋に追加。既存の指紋は全て維持した。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が成功。

## 描画対象を長くしたときの切り分け

デバッグ版 CLI を使用。上の例の `a b c` を順に繰り返して指定の長さで止め、
テストの `document` と同様に二等分し、枝ごとに `my partN = branch ...` を生成した。
各セルは別プロセスの経過秒、各条件 1 回の診断用観測である。速度改善の比較には使わない。
`run` はコンパイルを含む。「定義だけ」は `my handle` 以降を削った入力の型検査。

| 葉 | `check --types-full` | `run` | 定義だけ |
|---:|---:|---:|---:|
| 16 | 0.16 | 0.17 | 未計測 |
| 64 | 1.16 | 1.16 | 1.12 |
| 128 | 4.44 | 4.48 | 4.41 |
| 256 | 12 秒で計測打ち切り | 未計測 | 未計測 |

呼び出しと handler を外しても時間の増加が残る。次の調査は定義群の検査について、
具体的な描画先の制約を開く処理と辞書解決の回数を分けて行う。
この測定だけでは支配的な処理や漸近計算量は特定できない。
