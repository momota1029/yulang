# 範囲編集と文書の型の再利用（2026-12-17）

基点は `bc9c13b0e`。[前回](2026-12-16-incremental-front.md) の構文木共有と
名前解決を両側で有効にし、編集範囲の直接指定と本文に依存しないスキームの共有を検査した。
[核の扱い](../design/2026-12-15-unified-inference.md) と
[照合用テスト](../../crates/yu-core/src/effect/nominal/syntax/script/rows/incremental/edit_tests.rs) を参照。

## 呼び出し方

```rust
let mut session = Incremental::default();
session.inspect_script("say \"前\"".into()).unwrap();
let (script, types) = session.inspect_edit(5..8, "真ん中").unwrap();
assert!(session.matches_source("say \"真ん中\""));
```

```js
const p = new Playground();
p.run('say "前"');
const result = JSON.parse(p.run_edit(5, 8, "真ん中"));
```

- 最後にコンパイルに成功した入力を基準に、UTF-8 バイトの半開区間を置換する。
  JavaScript の文字列添字とは区別する。最初の入力は全文で与える。
- 範囲外、逆順、文字の途中、コンパイルの失敗では基準を変えない。実行時に失敗した場合も
  コンパイル済みの変更は残る。`run_edit` は新しい VM を使う。
- 既存のブラウザー UI はワーカーへ全文を送る。この場合も型の共有は働く。
  範囲を知っている Rust または Wasm の呼び出し元は直接指定すれば全文比較を省ける。

## 何が再利用されるか

1. 構文木の該当箇所から古いトークンを取り出し、置換部分以外の左右を保つ。
   整数・通常の文字列・引用本文で前回と同じ字句検査を満たす場合は、祖先だけを再構築する。
   成功すれば全文のコピーも走査もこの編集処理では行わない。木が次の入力を保持する。
   一括解析への移行時には必要に応じて木を文字列に戻す。トークン自体の長さと祖先の子の数には依存する。
2. ファイル直下で引用を直接束縛する場合、平文一つの置換で段落の判定に必要な
   空白の区別を保てば、型入力列が変わらない。`reused_quotes` は以前のスキームを
   復元した束縛数。型変数の捕捉、出自、名義型のキー、呼び出し位置ごとの計画などが
   残るときは共有を見送る。`JoinInline` の表は宣言位置も含めて照合する。
3. 新しい木の本文と埋め込みを使って、実行コードとすべての描画呼び出しを組み立てる。
   変更された埋め込みの型が別の枝の制約に影響する一般の場合は文書を再推論する。
   コード生成・実行・組版を含めた全体が編集距離だけで決まるとは限らない。

## 計測

Linux、Core i7-12700、rustc 1.100.1、release。CPU 4 に固定して同じプロセス内で
各 1 組のウォームアップ後に順序を交互に入れ替えて 3 組を測った。
以下は中央値と括弧内に最小〜最大。計測器 1 プロセス、実時間 0.089 秒。
事前の release ビルドに 102 秒。

```sh
cargo test --release -p yu-core --features syntax --lib --no-run
# binary は上の Executable unittests 行に出たパス
taskset -c 4 "$binary" incremental::edit_tests::paired_range --ignored --nocapture --test-threads=1
```

| 区間 | 全文を受け取る差分処理 | 範囲指定を使う差分処理 |
| --- | ---: | ---: |
| 32,769 要素の引用の構文木更新 | 8.203 µs（6.441〜8.239） | 2.901 µs（2.697〜3.330） |
| 257 要素の文書、公開型とコード生成まで | 5.877 ms（5.397〜7.068） | 2.574 ms（2.571〜2.679） |

- 前者は「中央」と「真ん中」の置換で、全文から変更位置を求める処理と範囲指定を比較した。
  同じビルド内の比で約 2.83 倍。構文木の一致検査は計測外。
- 後者は本文と 128 個の埋め込みを交互に置いた。どちらも差分解析を使い、
  全文側だけ計測直前に引用のスキームを破棄した。両方の改善を合わせて約 2.28 倍。
  全文側の入力文字列は作成済み。公開型、直列化した VM イメージ、実行結果と標準出力の
  照合は計測外。初回コンパイルや、ブラウザーからの転送速度の比較は行っていない。

## 検証

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace` が成功。
- `yu-core` の `syntax` 付きライブラリ、構文とスクリプトの 16 テストバイナリ、
  `yu-playground` で 1,000 件成功、既定で 5 件除外。うち上記の計測 1 件を別途実行。
  不正なバイト範囲、診断からの復帰、全文との切り替え、単独の埋め込みへの変化、
  描画を二度行う場合の作用を検査した。
- `sh web/playground/scripts/build-wasm.sh` と `node web/playground/scripts/check.mjs` が成功。
  Wasm で 11 例と編集 API の UTF-8 範囲、診断、再実行を検査した。
- Lean の `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例が成功。
  `Quoted.edit_inputs` は `propext`、`Quoted.edit_inference` は
  `propext`、`Classical.choice`、`Quot.sound` に依存する。
  Rust の字句判定とスキームの再利用条件の正しさはテストによる確認にとどまる。
- 固定 census とブラウザーの画面操作は今回の検査に含めていない。
