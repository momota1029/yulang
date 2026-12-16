# 編集後の型推論と一括推論の照合（2026-12-16）

基点は `3b13c10cd`。標準 prelude の単一ファイルを同じ `script::Incremental` で
繰り返し検査する。比較対象は同じ版の `Prelude::inspect_script`。同じ入力を
再実行する Playground の既存の結果再生は計測に含めない。
[§6 追補](../design/2026-12-15-unified-inference.md) と
[Lean](../../lean/Yulang/Incremental.lean) に前提を記した。

## 正しさ

[script_incremental](../../crates/yu-core/tests/script_incremental.rs) で公開型の列、
VM の末尾の値と標準出力を一括処理と照合した。失敗例では診断のデバッグ表現を照合した。

- 3 関数中 1 関数の戻り値を `1` から `2` に変えると解き直す成分は 1、
  `false` に変えると 2。同じソースで再検査すると 0。別名でも等しい型の
  スキームが同一の割り当てを指し、その一方の型を変えると共有が外れることも検査した。
- 相互再帰とその分割、参照先の入れ替え、行の変更、先頭への改行・関数の挿入、
  エラー後の復帰、弱い変数を含む束縛を検査した。宣言列の変更は全体を無効化する。
- 関連型の変更と競合する impl の追加で過去の解を採用しない。
  [Yumark の引用](2026-12-16-type-sharing/quotation.yu) で「前」を「冒頭」に変えると
  辞書の解が再利用され、出力は今回の本文になる。辞書の再検査も必要であり、
  この例での時間短縮は測っていない。
- Playground の編集では、呼び出し側の型を再利用したまま出力が `1` から `2` に変わる。
  `cached` と `replayed` はいずれも偽。

## 時間

推論を省いたときに構文解析、型表示用の列の構築、コード生成を含む編集時間が
縮むかを調べた。VM の実行と結果の比較は時計を止めてから行う。単一の親関数
`our leaf x = 1` とそれを参照する 1,023 関数で、親の整数を 1 と 2 の間で入れ替えた。
初回は 1,024 成分を解き、子の型ノード 2,046 回とスキーム 1,023 回を共有した。
各編集で 1 成分を解き直し、1,023 成分を再利用した。各回の全文の走査、依存グラフの
構築と分割、構文木と入力辺の照合、公開型の取り出しとコード生成が残る。

Linux、Core i7-12700、rustc 1.100.1、release。各行でウォームアップ 1 組、計測 3 組。
一括と差分の実行順を交互にした。単位は µs、中央値と最小〜最大を示す。

| 版と条件 | 一括 | 差分 |
| --- | ---: | ---: |
| 試作時 | 25,961（21,218〜31,669） | 18,478（16,546〜22,515） |
| 保存対象を正確な型キーがある成分に限定後、他のビルドと並行 | 39,642（35,842〜42,000） | 35,935（32,668〜39,497） |
| 同じバイナリ、検査終了後、CPU 4 に固定 | 30,149（30,027〜30,188） | 25,814（20,125〜30,204） |

```sh
cargo test --release -p yu-core --features syntax --test script_incremental paired_edits -- --ignored --nocapture
# 直前の Running 行の実行ファイルを使う
taskset -c 4 "$binary" paired_edits --ignored --nocapture
```

計測プロセスは計 3 回。最初の 2 回のビルド込みで約 182 秒、テスト本体の合計は
1 秒未満。並行ビルド中は差が 10% 以内だったため、最後の 1 回は CPU を固定した。
固定時は中央値で約 14% 短縮し、1 組は一括 30,149 µs、差分 30,204 µs とほぼ同じだった。
初回の負担、一般の文書全体での効果、入力長に対する漸近的な改善はこの比較から決まらない。

## 検証範囲

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`。
- `cargo test -p yu-core --features syntax --lib` と同じ機能の `script_docs`、
  `script_incremental`、`script_modules`、`script_order`、`script_rows`、`script_poly`、
  `script_handlers`、`script_methods`、`script_handler_state`、`script_weak`、
  `script_operation_callbacks`、`script_stored_arrows`、`scripts`。
  `cargo test -p yu-playground`、`cargo build -p yu-playground --target wasm32-unknown-unknown --release`。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例 13 件。
  `Incremental.update_exact` と `cut` は `propext`、`Quot.sound`、`sound` はさらに
  `Classical.choice` に依存する。Rust の依存抽出が完全であることは未証明。
- ブラウザでの実測、全 census、差分実行、差分組版は対象外。
