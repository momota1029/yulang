# Yumark の組版とアプリの HTML 配布

これは移行前の検査記録である。現在の[配布手順](../../apps/yumark-app/web/README.md)と
[Rust 版の検査記録](2026-12-24-yumark-native-web.md)も参照。
当時のスクリプトは `git show d17e859d0b:apps/yumark-app/web/paper.mjs` などで参照できる。

2026-12-24 JST、`8224c7740d` に変更を加えた版。
対象は [yumark-app のビルダー](../../apps/yumark-app/web/README.md)、
組版原稿 3 件、アプリ 4 件。言語の構文と意味規則は変えていない。

## 生成と検査

Linux x86_64、rustc 1.100.1、Node.js 26.14.0、Wizer 11.0.3、
wasm-bindgen 0.2.130、Chromium 159.0.8154.58、Playwright Core 1.66.0 を使用した。
リポジトリのルートから[手順](../../apps/yumark-app/web/README.md)に従って
`YUMARK_FONTS`、`WIZER`、`CHROMIUM` を設定した。
組版用には専用のビルド先を使い、`MATH_PDF` にビルドした実行ファイルを指定した。
出力先をそろえた再現コマンドを示す。

```sh
app=apps/yumark-app
paper="$app/web/paper"
out=target/yumark-web
mkdir -p "$out"
cargo build --locked --release -p yu-core --features syntax,pdf --example math_pdf
node "$app/web/paper.mjs" "$paper/main.yu" "$out/article.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
node "$app/web/paper.mjs" "$paper/panel.yu" "$out/panel.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
node "$app/web/paper.mjs" "$paper/area.yu" "$out/area.html" \
    "n = 2" "n = 4" "n = 8" "n = 16"
node "$app/web/paper/check.mjs" "$out"

node "$app/web/build.mjs" --precompute "$app/examples/variance.yu" "$out/variance.html"
node "$app/web/build.mjs" "$app/examples/latency.yu" "$out/latency.html"
node "$app/web/build.mjs" "$app/examples/book.yu" "$out/book.html"
node "$app/web/build.mjs" --standalone "$app/examples/studio.yu" "$out/studio.html"
node "$app/web/check.mjs" "$out"
```

値はファイルのバイト数。HTTP 転送サイズや実行時間は測っていない。

| ファイル | HTML | 最初の操作で読む共通部分 | 同じ操作で読むアプリ固有部分 |
| --- | ---: | ---: | ---: |
| article.html | 50,891 | 0 | 0 |
| panel.html | 32,164 | 0 | 0 |
| area.html | 47,753 | 0 | 0 |
| variance.html | 8,419 | 0 | 0 |
| latency.html | 14,407 | 4,067,928 | 1,117,615 |
| book.html | 14,296 | 4,067,928 | 1,149,551 |
| studio.html | 5,188,342 | 0 | 0 |

`studio.html` は Wasm も含めた単一ファイルのため、操作前に全体の転送がある。
Wasm のコードとデータは gzip 圧縮後、ファイルからも開けるように Base64 で格納している。

## 組版結果の照合

- 当時の紙面の検査 `web/paper/check.mjs` では候補ごとに
  `math_pdf --html` の出力を別に作った。3 原稿それぞれのボタン 4 通りについて、
  追加した操作欄だけを隠し、幅 960、375、320 CSS px で全ページの PNG を比較した。
  36 組が一致した。JavaScript 無効時の初期表示と印刷用 CSS の表示も照合した。
  対象は同じ Chromium、同一の画面幅・書体である。
- スライダー版では初期値を途中の候補に置いた。未操作の表示、連続入力、初期値への戻りを検査し、
  幅 320 CSS px で候補ごとの画像を照合した。分数の分子と分母、図のパス数、
  本文に埋めた分割数、変化しない数式の DOM ノードが残ることも検査した。
- 別途、`panel.yu` の `n = 2` から `n = 160` までの 159 個の出力を保存し、
  同じ `web/paper/compose.mjs` に渡した。
  初期値は `n = 24`、生成した単独の HTML は 37,625 バイト。
  元の 1 通りの HTML は `n = 24` で 24,768 バイトだった。
  幅 360 CSS px で 159 通りすべてについて、操作欄を除く画面の PNG が
  通常の組版と一致し、3 個の分数の分子と分母も期待した整数になった。
  各候補の生成にはそれぞれ組版を要する。
  配布用ファイルは [README のスライダーの例](../../apps/yumark-app/web/README.md#選択肢を増やす)で再現できる。
- 選択肢を省略した `examples/yumark_blog/main.yu` でも、スクリプトがなく、図と数式を含む
  全体の画像が幅 1080、375、320 CSS px で通常の HTML と一致した。
  `n = 0` と書体不足でそれぞれビルドを失敗させ、前の HTML が残ることを確認した。
- 球面の記事で `n = 100`、面積の記事で `n = 8` を選び、Chromium の A4 印刷と
  同じ選択を与えた `math_pdf --flow` の PDF を確認した。それぞれ 1 ページ。
  HTML と PDF は改行・ページ割りの規則が異なる。両者の画素一致は検査していない。

## アプリの操作

- `cargo test --locked -p yumark-app -- --test-threads=2` が成功した。
  [事前計算のテスト](../../apps/yumark-app/tests/precompute.rs)では分散の全 16 遷移と
  通常のクリックを照合した。表示が同じで状態が異なる場合、編集欄、上限を超える状態数、
  実行時に失敗するボタンも検査した。
- 当時のブラウザ検査 `web/check.mjs` が成功した。
  JavaScript を無効にした状態でも初期値を読めた。オフラインでの操作、入力の正規化、
  キャレットと変換中の入力、入力エラーと取り消し、画面に埋め込む文字列も検査した。
  事前計算した画面の切り替えでは追加のスクリプトと Worker は不要だった。
- ループバックの HTTP では、初期表示とタブ切り替えで計算用ファイルを要求しなかった。
  初回取得を保留した間の複数の編集を反映し、別のアプリを開いても、
  キャッシュ可能な応答の共通部分は 1 回しかダウンロードしなかった。
  アプリ固有部分の取得を 1 回失敗させ、再試行で入力が反映されることも確認した。
- 不正な原稿、事前計算できない編集欄、拒否されるボタンでビルドを失敗させ、
  前の HTML が残ることを確認した。ファイル名の異なる過去の計算用ファイルは自動削除しない。

## 核と適用範囲

[ScreenPublication.replay](../../lean/Yulang/ScreenPublication.lean) は、
各ページを内部状態と画面の組に対応させる。各ボタンの 1 ステップが
通常の実行と一致するという前提に、ボタンが存在しない場合も含めた。
この前提から、ページの再訪を含む任意の有限のボタン列について、
表示の列と最後まで実行できたかどうかが一致する。
`lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` が成功し、
この補題の公理は `propext` だった。Lean CI の実行例 24 件も通った。

組版原稿の候補は通常のファイル読み出しと原稿の実行で計算する。
紙面の合成と操作欄、アプリの画面表はホストが扱う。
核に HTML や UI の操作を追加していない。Rust の列挙器が上の前提を満たすこと、
HTML の符号化、ブラウザの画面更新、Wasm の動作と Rust の全体的な対応は定理に含まない。
Wasm 版は各操作で検査済みのプログラムを実行する。
ブラウザに渡すのは画面の差分だが、内部の全計算が差分化されているわけではない。
他のブラウザと実サイトの配信設定は検査していない。
