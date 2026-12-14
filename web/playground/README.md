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
playground 用の Wasm は 16 MiB のスタックを確保し、構文解析で同時に入れる
文法規則の深さを 64 に制限する。`playground-stack` を有効にした wasm32 が
対象で、CLI のスタック検査は従来どおり。テストでは標準 prelude の読み込み、
12 重の括弧の受理、2,048 重の拒否、その直後の実行を検査する。
[Wasm の計測結果と再現手順](MEASUREMENTS.md)では編集と再実行を分けている。

Worker は直前にコンパイルできたソースと実行イメージを一組だけ保持する。
`run` はソース全文が一致した場合に限り、前回成功した標準出力と評価結果を
再利用する。保持する出力バッファと評価結果の合計容量は 256 KiB まで。
ソースが異なる場合は再コンパイルし、失敗した入力には診断だけを返す。
実行時エラーではその時点までの標準出力を表示する。エラーは再利用しない。

開発者ツールの `cached` は実行イメージが一致したこと、`replayed` は保存した
結果を返したことを示す。Wasm API の `rerun(source)` は実行イメージを再利用
できる場合も新しい VM で実行する。現在の VM は外部からの入力を受け取らず、
出力は Worker 内で捕捉する。時計、乱数、ファイルなどを導入する際には、
その影響を受ける実行を結果の再利用から除外する必要がある。

## Yulang2 との対応

画面、日英表示、配色、検索とソース位置の表示は `origin/main` の
`d4c8bc8fc` から移植した。[選択肢](src/examples.ts)はリポジトリの
`.yu` ファイルを直接読む。Yulang2 の全 19 例（通常 16 例とエラー 3 例）を
そのまま収録した。[文字列マッチ](../../examples/playground/string-match.yu)は
同じ字下げに続く parser pattern と `starts_with` を使う。
[設定ファイル](../../examples/playground/config.yu)は、文字列から節とキーで
値を取り出し、ポート番号を `to_int` で整数に変換する。

[非決定 list](examples/yulang2-nondet-list.yu) では
標準ライブラリの `each` が発生させた要求から `.list` を選ぶ。
比較用の[明示した handler](../../examples/playground/nondet-list.yu)も
同じ順の 9 個の和を得る。
起動時の[ツアー](../../examples/showcase.yu)は旧版のソースのまま、
ピタゴラス数の組をタプルとして収集する。
[非決定 once](../../examples/playground/nondet-queue.yu) は、上限のない範囲から
最初の解を探す。失敗したら最も古い継続を取り出して探索を続ける。
[対角探索](../../examples/playground/nondet-once.yu)は最大辺を増やしながら
各段階で有限個の組を調べ、最初の解を得る。元のキューを使う探索とは順序が異なる。
番号付き CLI 例からは [ログを集める handler](../../examples/10_effect_handler.yu)
も収録した。二つの `out::say` を捕捉してログを返す。ほかの 4 例は shallow handler と
multi-shot 継続による探索を扱う。ブラウザーの例数と移植済みの例数は区別する。

型欄は同じコンパイルで得た公開宣言のうち、スカラーの署名、初期化した値、
タプルや匿名レコード、[高階関数の型と effect 行](../../examples/README.md)などを表示する。
`our apply f x = f x` は呼び出しを書かなくても
`('a -> ['e] 'b) -> 'a -> ['e] 'b` と表示する。
`our call r x = r.run x` では、field に格納した関数と呼び出し結果の行の対応を
`{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b` と表示する。
`our pick {x=1} = x` の型は `{x?: 'a} -> ('a | int)` となる。
`our supplied () = pick(x=true)` では既定値を使わないので、`() -> bool` となる。
`our with_port r = {..r, port: 8080}` の型は
`{port?: 'a, ..} -> {port: ('a | int), ..}` となる。
`..` は、引数のほかの field も結果に引き継ぐことを表す。
インラインの子モジュールが公開する型は `util::apply` のような修飾名で表示する。
`use` で付けた別名は表示に追加しない。別ファイルの読み込みは CLI で扱う。
診断はバイト位置をエディターの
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

- 全 19 例で、画面から読み込むファイルの内容を旧版の文字列と照合する。
  通常 13 例は旧版の出力番号を考慮して新旧 Wasm の標準出力を比較する。
  非決定 once は別に、元のソースを新版で実行し、旧軽量版では末尾の
  `.say` を除いた式を実行する。前者の標準出力と後者の戻り値を照合する。
  旧軽量版では `.say` を含む例が標準ライブラリ全体を要求するためである。
- 文字列マッチと設定ファイルも旧版では標準ライブラリ全体を要求する。
  新版で標準出力と評価欄を期待値に照らして検査する。
  旧版の `crates/wasm/src/playground_tests.rs` は文字列マッチの 4 行と、
  設定ファイルの出力に `8080` と `api` が含まれることを検査していた。
  新版では設定ファイルも 2 行全体を検査する。
- エラー 3 例は新版で診断の種類、範囲が空でないこと、出力がないことを検査する。
  旧版の軽量ビルドは診断時に標準ライブラリ全体を要求するため、診断同士は比較しない。
- 追加の 59 例で、走査、継続、列挙型、条件式、算術の値を旧版と照合する。
  このうち 12 例は `Fold` の部分適用、ユーザー定義の走査順、分岐するコールバックなどを扱う。
  ほかの 6 例は `for` と `loop::for_in` での制御操作、複数行のラムダ、
  局所関数の変数の捕捉、`any` の分岐からの `redo` を扱う。
  状態を渡す handler の 7 例では、裸の再開、状態を変えての複数回の再開、
  腕からの再送、再開の省略、部分適用、引数の順序、正常終了の腕の加算を検査する。
  四則演算を含む 4 例では、関連型を含む公開型も旧版と直接比較する。
  計算で得た関数を保存する 4 例では、弱い型変数を `'_a` の形で表示し、
  複数箇所の制約を集めた後の型を新版で検査する。
  さらに 6 例では返された callback の保護、レコードの同じ位置にある関数の行、
  同じ関数を別の束縛で作り直した場合の独立性を調べる。うち 4 例は公開型も
  旧版と直接比較し、残りの 2 例は §4.7 の値制限に従って新版の共有後の型を検査する。
  新版では Wasm と CLI の公開型も検査する。別に、[§3.6](../../spec/03-expressions.md#L225)
  で変更した `else` なしの `if` を真偽の両方で検査する。旧版はどちらも `()`、
  新版は選んだ腕の値を `opt` で返す。
- 保存した handler に渡す callback の衛生性も別に検査する。捕捉を許可した
  場合と省略した場合の組が、旧版では `(1, 1)`、新版では §5.4 に従い
  `(1, 42)` となる。後者の `42` は外側の handler の返り値である。
- `if` で異なる handler を選ぶ例は、両条件が定数の場合を含めて両版とも
  `[a, b]` が残る。実行時は [§5.5](../../spec/05-effects.md) に従い、
  新版では `hb` を選んだ場合に `b::get()` を内側で捕捉して `5` を返す。
  旧版の軽量 Wasm では外側の `20` になる。この差を腕の順序を入れ替えても検査する。
- CLI は番号付きの全 13 本を標準入力から実行し、標準出力と全トップレベル式の評価結果を
  期待値と照合する。`12_cast` は宣言だけで評価欄は空になる。
  `06_undet_once` と `10_effect_handler` は収録したファイルと旧版のソースの一致を確認し、
  旧版の Wasm でも標準出力と評価結果を照合する。`06` の戻り値は新版の
  評価欄で `opt::` が付く点を考慮する。
