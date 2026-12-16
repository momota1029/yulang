# Yumark の参照名の差分処理（2026-12-17）

[前回](2026-12-17-incremental-leaves.md) の `11cca9621` を基点に、`\eq;` を
`\count;` に替えるときの全文解析と、引用の入力列を作り直す処理を対象にした。
言語の文法と、描画するときの評価順は変えていない。

## 境界

1. [範囲編集](../../crates/yu-core/src/effect/nominal/syntax/surface/edit.rs) は、
   既存の `YmInlineRef` の名前が一つの識別子のままかを、通常の Yumark パーサーと
   同じ関数で判定する。両端の区切りがそのままなら、参照全体の選択にも対応する。
   モジュールの読み込みに影響する綴り、区切りの変更や不正な文字は一括解析へ戻す。
   名前を変更した場合、構文木を共有しても字句上の依存辺は作り直す。
2. 初回に引用を走査するとき、本文・改行の各トークンと埋め込み一つをそれぞれ一要素とし、
   埋め込みの位置を昇順に記録する。文書の内部木は 32 個ずつ左から詰めるため、
   [変更した参照から上る経路](../../crates/yu-core/src/effect/nominal/syntax/yumark/surface.rs)
   から 32 進で位置を復元できる。この位置は Unicode のバイト長の変化に依存しない。
   描画で観測する二分木とは別である。
3. 位置を二分探索して、先に本文があるときだけ 1 を足すと、
   [辞書要求の番号](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/quote/slots.rs)
   が分かる。前回と同じく、直接参照できる閉じたスカラーで、描画先が開いたままの
   引用が対象。関数呼び出しの名前を変えた場合も構文を共有できるが、その入力は再推論する。
   `indexed_quotes` は位置から直接修正できた引用の個数を表す。
4. 元のスキームの矢印の行を共有する。入力が元と異なる箇所だけを昇順に持ち、
   型を元に戻したときは該当する差分を取り除く。変更後の名前を解決し直し、
   新しい型で辞書を選ぶ。失敗した版を次の編集の基準にはしない。

埋め込み数を n、元と型が異なる箇所数を k とすると、位置表に 4n バイトを使う
（配列の管理情報を除く）。位置表の検索は O(log n)、変更のある差分列のコピーは O(k)。
このほかに木の経路のコピー、名前解決がある。全文を送る API では差分の探索、
公開型の全文表示や具体化、実行コードの生成では全体をたどる処理が残る。

## 照合と計測

[参照名の編集](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests/leaves.rs)
と[構文と位置](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/front_tests.rs)
のテストを使用。公開型、構文木、診断、実行イメージ、評価結果と標準出力を一括処理と照合。
異なるバイト長の名前、最初の本文の前後、同じ型の別の値、全体を送り直す編集、
関数の呼び先の変更、壊れた区切りを含めた。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は上の Executable unittests 行のパス
taskset -c 4 "$binary" paired_reference --ignored --nocapture --test-threads=1
```

- `paired_reference` は埋め込み 129 か所の中央で、文字列と整数を交互に指定する。
  両側とも 130 件中 129 件の要求を再利用し、1 件だけを変更する。
  対照側には新しい全文を事前に用意して渡し、構文解析と引用の入力列の再検査を行う。
  差分側には変更範囲と置換文字列を渡す。どちらも公開型と実行コードを取得するまでを測る。
- `paired_reference_path` は埋め込み 16,384 か所の中央で `\a;` と `\数式;` を交互に
  指定する。比較するのは全文解析と、範囲編集で新しい構文木と格納位置を得る処理。
  型推論、実行コードの生成、実行、組版を含まない。計測外で毎回木の一致と、
  位置が一括走査の 8,193 番目の埋め込みを指すことを検査する。

Linux (WSL2)、Core i7-12700、rustc 1.100.1、release、CPU 4。別のビルドも並行。
1 プロセスで各 1 組の予熱後、順序を交互にして各 3 組を計測した。実時間 0.164 秒、
事前ビルド 75 秒。表は中央値と括弧内に最小〜最大を示す。

| 測定範囲 | 全文から開始 | 範囲編集 |
| --- | ---: | ---: |
| 129 か所、実行コード取得まで | 3.423 ms（3.379〜4.457） | 2.765 ms（2.638〜2.923） |
| 16,384 か所、構文木の更新と位置特定 | 13.813 ms（13.174〜13.880） | 12.132 µs（11.398〜16.193） |

同じビルド内で比較し、129 か所の例で中央値が約 19% 減った。前回の計測では対照側で
引用の型情報も破棄しており、比較条件が異なる。矢印に付随する行の共有には通常の推論でも
矢印ごとに参照カウント付きの領域を確保する。この変更だけの時間・メモリへの影響、
census 全体、差分実行と組版は測っていない。

## 検証

- [§6 追補](../design/2026-12-15-unified-inference.md) の `slot_edit`、`slot_demand`、
  `slot_exact`、`slot_rows`、`slot_sound` を追加。`lake build --wfail`、
  `lake env lean --trust=0 Audit.lean` と CI 実行例 13 本で検査した。
  追加した定理の公理は `propext`、`Classical.choice`、`Quot.sound` の範囲内。
  格納木と Lean の列の対応、Rust の構文解析と名前解決の正しさは未証明。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` に成功。
  `yu-core` の syntax 有効の lib と統合テスト 16 対象、`yu-syntax` の lib の Yumark 関連、
  `yu-playground` で合計 1,073 件成功、8 件 ignored。うち計測 2 件を別途実行。
- `sh web/playground/scripts/build-wasm.sh` と `node web/playground/scripts/check.mjs` で
  Wasm の 11 例と範囲編集、再実行の検査が通った。
