# Yulang Playground

[WebAssembly 用の入口](../../apps/yu-playground/src/lib.rs)から、CLI と同じ
`Prelude`、スクリプトの推論器、VM を呼ぶ。編集と字句の色分けは画面側、
コンパイルと実行は Web Worker が担当する。実行中に停止ボタンを押すか
コードを編集すると、その Worker を終了する。再実行は Ctrl+Enter または ⌘+Enter。

## ビルドと検査

Rust、Node.js、npm とシェルを使用する。以下はリポジトリ直下から実行する。

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --bin wasm-bindgen --version '=0.2.130' --locked
cd web/playground
npm ci
npm run build
CHROMIUM="$(command -v chromium)" npm test
```

`CHROMIUM` は Chromium の実行ファイルを指す。Playwright 用の Chromium を
インストール済みの場合は省略できる。`npm test` はビルド済みの Wasm と
`dist/` を検査する。開発用サーバーは `npm run dev` で起動する。
Rust の変更後は `npm run build:wasm` で再生成する。
[Wasm の計測結果と再現手順](MEASUREMENTS.md)では編集と再実行を分けている。

Worker は直前にコンパイルできたソースと実行イメージを一組だけ保持する。
同じソースの再実行でも VM の状態と出力は毎回新しくする。ソースが異なる場合は
再コンパイルし、失敗した入力には診断だけを返す。実行時エラーでは
その時点までの標準出力を残す。標準入力やローカルファイルへのアクセスは提供しない。

## Yulang2 との対応

画面、日英表示、配色、検索とソース位置の表示は `origin/main` の
`d4c8bc8fc` から移植した。[選択肢](src/examples.ts)はリポジトリの
`.yu` ファイルを直接読む。Yulang2 の 19 例のうち、通常 12 例とエラー 3 例を
収録した。文字列マッチは連続する腕にコンマを付け、接頭辞の検査を
[文字列パターン](../../examples/playground/string-match.yu)で記述した。

さらに[非決定 list](examples/yulang2-nondet-list.yu) は元のソースのまま動作する。
標準ライブラリの `each` が発生させた要求から `.list` を選ぶ。
比較用の[明示した handler](../../examples/playground/nondet-list.yu)も
同じ順の 9 個の和を得る。
起動時の[ツアー](../../examples/playground/tour.yu)はピタゴラス数の組を
文字列にしてから明示した handler で収集する。無限の選択肢に対する
`.once` と設定ファイルは未移植。
[対角探索](../../examples/playground/nondet-once.yu)は最大辺を増やしながら
各段階で有限個の組を調べ、最初の解を得る。元のキューを使う探索とは順序が異なる。
ほかの 4 例は shallow handler と
multi-shot 継続による探索を扱う。ブラウザーの例数と移植済みの例数は区別する。

型欄は同じコンパイルで得た公開宣言のうち、スカラーの署名、初期化した値、
展開済みのタプルなどを表示する。効果行や高階関数など、型の表示は一部未対応。
モジュールを含む入力では公開型を収集しない。診断はバイト位置をエディターの
位置に変換する。旧版の関連箇所や説明文の翻訳は含まない。

## 旧版のソースを変更せずに検査する

[互換性の検査](scripts/originals.mjs)は `yulang2-oracle` タグから直接、
旧画面の TypeScript に埋め込まれた 19 例と、番号付きの CLI 例 13 本を読む。
これらの入力は計測に使った `d4c8bc8fc` と同じ。
[比較用のビルド手順](MEASUREMENTS.md#再現)で旧版の `$d/old-js` を生成した後、
リポジトリ直下で次を実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yulang
timeout 45s node web/playground/scripts/originals.mjs "$d/old-js" target/debug/yulang
```

- 通常 12 例は旧版の出力番号を考慮して新旧 Wasm の標準出力を比較する。
  エラー 3 例は新版で診断の種類、範囲が空でないこと、出力がないことを検査する。
  旧版の軽量ビルドは診断時に標準ライブラリ全体を要求するため、診断同士は比較しない。
- CLI は 11 本を標準入力から実行し、標準出力と全トップレベル式の評価結果を
  期待値と照合する。`12_cast` は宣言だけで評価欄は空になる。
- `Pending` は出力を照合できていない例を示す。画面ではツアー、文字列マッチ、
  設定ファイル、非決定 once の 4 本、CLI では `06`、`10` の 2 本。
  後者は `check` のみ行う。これらが受理されるようになっても、出力を検査するまで
  一致数には含めない。終了コード 0 は全例の互換性を意味しない。
