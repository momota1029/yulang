# 組版済みの候補を最初の変更時に取得する

[原稿内の整数入力](2026-12-26-paper-inputs.md)の発行時に `--lazy-data` を指定できる。
[発行手順](../../apps/yumark-app/web/README.md)に四つの配布方法を記載した。
ここでは `--external-js` を共通にして、候補を取得する時点を変えた場合を比較する。

## 最初に取得する量

Linux x86-64、Rust 1.100.1、gzip 1.14 で検査した。
HTML と JS をファイルごとに `gzip -n9c` で圧縮したバイト数を示す。
初期値で開き、キャッシュのない状態で HTML と操作用 JS を一度ずつ取得するとした。
「追加」は最初の変更で一度だけ取得する候補ファイル。「合計」はその取得までを含む。

| 原稿 | 通常の外部 JS での初回 | `--lazy-data` での初回 | 追加 | 合計 |
| --- | ---: | ---: | ---: | ---: |
| [球面と立方体の影](../../apps/yumark-app/web/paper/projection.yu) | 86,414 | 24,592 | 61,688 | 86,280 |
| [タイル](../../apps/yumark-app/web/paper/rectangle.yu) | 16,771 | 11,729 | 4,997 | 16,726 |
| [ログの区間集計](../../examples/config-file-text/latency/interval.yu) | 28,935 | 12,350 | 16,478 | 28,828 |

操作用 JS は分割時に 3 本とも同じ 2,493 バイトになった。同じ場所から配信し、
2 本目以降でこのファイルのキャッシュを使える場合、3 本を開く合計は 132,120 バイトから
43,685 バイトになる。3 本とも操作すると計 126,848 バイトになる。
初期値以外を指定したリンクでは、開いたときに追加分も必要になる。
最初の変更には 1 回の通信待ちが増える。HTTP ヘッダー、配信先の圧縮設定、遅延、
描画や展開の時間はこの比較に含めていない。

### 再現手順

同じ版の `yulang`、`yumark-app`、`math_pdf` と組版用フォントを用意し、リポジトリ直下から実行する。
元のログは `bins.yu` だけが読み、原稿は集計済みの 101 行を使う。

```sh
set -eu
work=$(mktemp -d)
cp apps/yumark-app/web/paper/projection.yu apps/yumark-app/web/paper/rectangle.yu "$work/"
logs=examples/config-file-text/latency
cp "$logs/interval.yu" "$logs/bins.yu" "$logs/a.txt" "$logs/b.txt" "$work/"
cd "$work"
unset MATH_PDF
yulang run bins.yu -- a.txt b.txt > bins.txt
mkdir normal lazy
for article in projection rectangle interval; do
    yulang paper --strip-source --external-js "$article.yu" -o "normal/$article.html"
    yulang paper --strip-source --external-js --lazy-data "$article.yu" -o "lazy/$article.html"
done
for file in normal/* lazy/*; do
    printf '%s ' "$file"
    gzip -n9c "$file" | wc -c
done
```

HTML 中の `script src` が初回の JS、`data-variants` が追加の JS を指す。
初期状態はどちらの HTML にも本文、図、数式の SVG、選択用テキスト、MathML を含む。

## 取得と表示の境界

[発行処理](../../apps/yumark-app/src/publish/paper/bounded.rs)は元と同じ分岐表と
組版済みの候補をまとめて圧縮し、ファイルの内容に応じた名前で HTML より先に書き出す。
[読み込み](../../apps/yumark-app/web/part.js)は自由入力と同じ方式で、
挿入したスクリプト要素から値を読み取ってその要素を取り除く。フォルダーを直接開いたときも動作する。
[要求の処理](../../apps/yumark-app/web/paper/bounded.js)は取得と展開を一つの Promise にまとめ、
最後の要求に対応する部分をすべて準備してから差し替える。取得に失敗した場合は、
途中で初期値に戻った場合も含めて [次の変更で再試行](../../apps/yumark-app/web/paper/lazy.js)できる。

[Lean のモデル](../../lean/Yulang/ScreenPublication.lean)では、
`Paper.Bounded.collect_missing` が一つでも欠けた応答を退ける。
`Paper.Bounded.deferred_exact` は有効な入力と正しい分岐表を仮定する。
最新の要求の取得が成功すると各問い合わせの評価値がそろい、
失敗または古い要求では直前のページが残る。通信、復号、入力の範囲補正、
Rust の生成処理、DOM との対応はこの定理の対象外である。

`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
[Lean CI](../../.github/workflows/lean.yml) の実行例 24 本が通った。
公理監査で報告された依存は `collect_missing` が `propext`、
`deferred_exact` が `propext`、`Classical.choice`、`Quot.sound` である。

## 回帰検査

`YUMARK_FONTS` と `CHROMIUM` を設定し、同梱する組版器をビルドしてから検査した。

```sh
export RUST_MIN_STACK=33554432
cargo build --locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yulang --bin yumark-app --example math_pdf
cargo test --locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yumark-app --test publish -- --test-threads=1
cargo test --locked -j1 -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --test yumark_web -- --ignored --test-threads=1 bounded:: lazy::
```

- [発行処理のテスト](../../apps/yumark-app/src/publish/paper/bounded/tests.rs)で、
  四つの配布方法が初期値の図と同一の候補を持つこと、ファイル構成を検査した。
  [引数のテスト](../../apps/yumark-app/tests/publish.rs)で不正な併用が既存の HTML を残すことを検査した。
- [ブラウザのテスト](../../apps/yumark-app/web/check/lazy.rs)では、最初の要求を保留して
  入力を続けたときの取得回数と最後の表示、インライン JS を許可しないページでのファイル共有、
  HTTP 503 の後に同じリンクを選び直した場合の復帰を検査した。
  ローカルファイルを一度取り除いた場合と、gzip 展開機能が使えない場合も検査した。
- 上記のテストに加え、タイルの最後の式だけに誤った `data-paper-slot` を与えた。
  横の枚数を 9 から 3 に変え、操作欄が隠れ、先に用意した図と面積を含め
  3 箇所とも初期状態の DOM 要素と内容が保たれることを Chromium で確認した。
- 同じ 3 原稿の四つの配布方法を Chromium 159.0.8154.58、Firefox 162.0.2、
  WebKitGTK 2.52.6 でローカルから開き、
  球面の 135 組、タイルの 72 組、集計の 5,050 区間を照合した。Chromium では
  幅 360、420、960 の初期画面を `369d495e48` の外部 JS 版と比較し、36 枚が一致した。
- 同じ旧版と分割後の HTML は、`script src` と `data-variants` を除いてバイト単位で一致した。
  旧版の操作用 JS に埋め込んだ候補と、新しいファイルに取り出した候補の Base64 文字列も一致した。
  単体 HTML はそれぞれ埋め込んだ JS が未圧縮で 111 バイト増えた。JS 以外の部分と PDF は一致した。
- 候補用、操作用の順に片方ずつ JS の出力先をディレクトリで塞いで発行した。いずれも
  既存の HTML を保持して終了した。発行に成功した 3 ファイルを日本語と空白を含む別の
  フォルダーに移し、`長方形 & タイル.html` を Chromium で開いて操作できた。

## 配布版の照合

`efbda73db1` にこの変更を加えた配布版と、文献の組版を含む `e2d2dd59d4` に同じ変更を載せた
配布版を比較した。ログの集計表、四つの配布方法で生成した HTML と JS、各原稿の初期値の PDF は
すべてバイト単位で一致した。`cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --workspace` も通った。

Linux 向けに `cargo yumark-web` と `cargo yumark-paper` で自由入力用の二つの Wasm を作り、
[ビルド手順](../../apps/yumark-app/web/README.md)のとおりに `YUMARK_WEB_RUNTIME` と
`YUMARK_PAPER_RUNTIME` を設定した。今回の 3 原稿はどの配布方法でも Wasm を読み込まない。
[配布物の検査](../../scripts/release/web-smoke.sh)では開発ツールを探索パスから外し、
展開した実行ファイルとフォントだけで公開できることを確認した。日英の README にある
射影のコマンドも同じ条件で実行し、上の再現手順と同じ 3 ファイルができた。

両版で自由入力を含む次のブラウザ検査 17 件が通った。ビルド時に `math_pdf` の
`spec`、`Dimensions`、`dimensions`、文献の組版を含む版の Wasm ビルド時に
`tex_symbols::letter` に未使用の警告が出た。

```sh
cargo test --release --locked -j1 -p yu-core -p yulang-lsp -p yumark-app \
    --features yu-core/syntax,yu-core/pdf --test yumark_web -- --ignored --test-threads=1
```

文献の組版との併用はタイルの原稿のコピーで調べた。文献の表題に `An $l_p$ space` を含め、
本文中と文献一覧の下付きの式が二つとも `msub` になることを確認した。本文の例で 6 × 6 に、
次にスライダーで 3 × 6 に変えると、面積と周長が切り替わり、二つの式と文献のリンクの
DOM 要素はそのまま残った。
