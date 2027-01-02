# JavaScript と React の例題を Yuami で解く

方眼ノートの注文数を変える、文具を名前で絞り込む、といった操作を Yuami で書く。
端末では48本の短いプログラムを個別に実行できる。ブラウザ向けには4本のアプリを用意した。
生成した HTML は React や Node.js をインストールしていない環境でも動く。

## まず注文数を変えてみる

リポジトリ直下で次を実行する。配布版ではビルドを省略し、`target/debug/yuami` を
`bin/yuami` に読み替える。

```sh
cargo build --locked -p yu-core -p yumark-app --features yu-core/syntax --bin yuami --bin yumark-app
apps=examples/web-recipes/apps
target/debug/yuami web --precompute "$apps/cart.yu" -o cart.html
```

`cart.html` を開き、［1 冊増やす］を押す。合計が 480 円から 960 円に変わる。
4 冊で在庫の上限に達し、［空にする］で 0 冊に戻る。
[買い物かごのソース](apps/cart.yu)では、`mcp::state()` から前回の冊数を読み、
`update` が操作を受け取って次の冊数を計算する。合計金額と在庫の表示はその冊数から作る。
React の [`Cart`](react.mjs) では同じ操作を `useReducer` に渡している。

| アプリ | 試す操作 | React 側の書き方 |
| --- | --- | --- |
| [買い物かご](apps/cart.yu) | 冊数を増減して合計と残りの在庫を見る | `useReducer` で数量を更新 |
| [商品の詳細](apps/panels.yu) | 用紙からサイズに切り替え、もう一度押して閉じる | 親が開いている項目を一つだけ保持 |
| [発送チェックリスト](apps/checklist.yu) | 包装、検品、発送の順で完了し、包装だけ取り消す | `useState` と `filter` で選択を更新 |
| [文具検索](apps/search.yu) | 「ノート」と入力してから［A6］に切り替える | 入力値から毎回表示内容を計算 |

```sh
target/debug/yuami web --precompute "$apps/panels.yu" -o panels.html
target/debug/yuami web --precompute "$apps/checklist.yu" -o checklist.html
rustup target add wasm32-unknown-unknown
target/debug/yuami web --standalone "$apps/search.yu" -o search.html
```

上の3本のボタン操作は `--precompute` であらかじめ計算できる。
自由入力のある検索は `--standalone` で Wasm を HTML に含め、ブラウザ内で絞り込む。
配布版に Wasm が同梱されていれば `rustup` の行は不要となる。
詳しくは[ブラウザ用 HTML の作り方](../../apps/yumark-app/web/README.md)を参照。

## 配列の操作を読み替える

```sh
target/debug/yuami run examples/web-recipes/search/paths.yu
target/debug/yuami run examples/web-recipes/search/choices.yu
```

どちらも `guide/ja, guide/en, api/ja, api/en` を出力する。リンクがないページの結果は空リストになる。
[写像して和を取る例](search/paths.yu)では、`pages.map(links).sum` でページごとのリストを順に連結する。
[選択肢を列挙する例](search/choices.yu)では、`links(each pages).each.list` でページとリンクを順に選び、結果を集める。
条件で一つでも一致するかを調べるときは `any`、全て一致するかを調べるときは `all` を使う。

| JavaScript | Yuami | 例 |
| --- | --- | --- |
| `xs.slice(i, i + size)` | `xs[i..<(i + size)]` | [ページ送り](arrays/page.yu) |
| `xs.reduce(f, initial)` | `xs.fold initial f` | [小計の加算](arrays/checkout.yu) |
| `xs.some(n => n === 0)` | `if any xs == 0: …` | [在庫切れ](search/some.yu) |
| `xs.every(n => n >= 60)` | `if all xs >= 60: …` | [全員合格](search/every.yu) |
| `xs.includes(key)` | `if any xs == key: …` | [拡張子の確認](search/contains.yu) |
| `xs.find(p)` | `xs.find p` | [最初の品目](search/item.yu) |
| `xs.findIndex(p)` | `xs.find_index p` | [最初の空席](search/position.yu) |
| `xs.flatMap(f)` | `xs.map(f).sum` | [経路の列挙](search/paths.yu) |

`find` と `find_index` は最初に条件を満たしたところで止まる。
値や0始まりの位置は `just` に包まれ、見つからなければ `nil` になる。
[空席の例](search/position.yu)では、JavaScript と出力をそろえるために `nil` を `-1` に変換している。
文字列の `find` は部分文字列を検索する。文字の位置は書記素単位で数える。

`use std::stats::methods::*` を読み込んだ原稿でも、`[[1], [], [2]].sum` は `[1, 2]`、
`[1.0, 2.0].sum` は `3.0` になる。空の列で連結を明示するには `my xss: list (list int) = []` のように型を指定する。

## 例題を選ぶ

| 題材 | 本数 | 例 |
| --- | ---: | --- |
| [配列](arrays/) | 10 | [挿入と元の値](arrays/insert.yu)、[番号付きのステップ](arrays/steps.yu) |
| [文字列](strings/) | 8 | [タグ](strings/tags.yu)、[絵文字を含むプレビュー](strings/preview.yu) |
| [レコードと表](records/) | 8 | [重複の除去](records/keys.yu)、[表の転置](records/columns.yu) |
| [検索と列挙](search/) | 8 | [既定値](search/missing.yu)、[条件を満たす位置](search/position.yu) |
| [状態の更新](state/) | 6 | [項目名の変更](state/rename.yu)、[更新関数の適用順](state/queue.yu) |
| [HTML の組み立て](views/) | 8 | [子要素の受け渡し](views/children.yu)、[条件付きの表示](views/conditional.yu) |

`views/` は固定の入力から HTML 文字列を作り、React が生成するマークアップと比べる小さな例である。
Yuami の文字列への埋め込みで HTML のエスケープは行われない。
[置換の例](views/escape.yu)の対象は本文中の `&`、`<`、`>` に限る。

## 結果を照合する

照合には Node.js 22 以上と npm を使う。ブラウザの検査には Chromium も必要になる。
リポジトリ直下で次を実行する。

```sh
npm ci --prefix examples/web-recipes
node examples/web-recipes/check.mjs target/debug/yuami
node examples/web-recipes/check.mjs target/debug/yuami search/
CHROMIUM="$(command -v chromium)" node examples/web-recipes/browser.mjs target/debug/yuami
```

`check.mjs` は各ファイルを別のプロセスで実行し、40本を [JavaScript の計算](reference.mjs)、
8本を [React の静的描画](views.mjs)と照合する。末尾にパスの先頭部分を付けると対象を絞れる。
`browser.mjs` は4つの HTML を一時ディレクトリに作り、[React 版](react.mjs)と同じ操作を送る。
初期表示と各操作後にボタンの文言、入力値、出力を比較し、終了時に一時ディレクトリを削除する。
