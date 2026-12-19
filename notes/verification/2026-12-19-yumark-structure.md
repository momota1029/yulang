# 見出し、リスト、局所変数の型表示

2026-12-19。公開済みの拡張 0.3.3（`3fda254523`）の後の変更を `37b5c85c22` で検査した。

## 原稿の編集

[一枚の紙で月まで届くか](../../examples/yumark_structure/main.yu)を開く。
「単位を変える」は「手元で試す」の子で、目次と本文に 1.1.1、後方からの参照に第1.1.1節と出る。
見出しを選択すると、言語サーバーは題名の範囲を返す。深さは原稿の記号から読み、
著者の `heading` を実行せずにアウトラインを作る。ID のない見出しも含む。
章をまたぐ採番と ID 付きだけの目次は文書クラスの仕事である。

1. 九回目の先頭を `9. ` から `99. ` に変える。子項目の次にある `1. ` は 100 番になる。
   同じ階層の番号のうち最も幅が広いものに合わせて、本文と子項目を右にずらす。
2. 先頭を 8 番に変え、継続行「角をそろえて」の先頭をタブ、改行を CRLF にする。
   見えている「角」の範囲は元ファイルの「角」の 3 バイトだけを指す。
3. 原稿を元に戻す。各版の PDF、原稿の位置情報、HTML は毎回新規に組んだ結果と一致した。
   HTML は幅 980 px と 390 px で折り返しと字下げを確認し、目次から h3 まで移動した。

Linux の CLI、Linux と Windows x64 の Canvas、Chromium の Wasm から得た初版の PDF は、
同じ Latin Modern Math・原ノ味明朝・原ノ味角ゴシックで各 43,169 バイト、内容も一致した。
ブラウザでは開始番号の編集で描画が変化し、復元後は最初の画素と一致した。
末尾の見出しだけでも標準論文の混植版は組める。固定行高の重み付き組版の規則は維持した。

## 型と補完

次の本体に 4 通りの線分を列挙する作図原稿を使った。短い再現例は
[標準入出力の検査](../../tools/census/yulang_lsp.py)にある。

```yulang
my threads n =
    my c = 10200
    my lines = nondet::list:
        my x = std::int::div(10000 * each 1..<n, n)
        my y = 10000 - x
        each [(c+x, c, c, c-y)]
    lines
```

作図原稿は宣言を含む `c` の 17 箇所が `int`。`x` と `y` も `int`、
`lines` は `list (int, int, int, int)`。Linux と Windows の標準入出力、および Linux 版
VS Code のホバーで確認した。単独の関数で `c` の初期値を数から文字列に変え、取り消すと
`int`、`str`、`int` と変わった。推論に失敗した箇所や一部のラムダの引数では、字句上の分類だけを返す場合がある。

## 核との関係

[実行用の文書の仕様](../../spec/yumark.md)に従い、リストの各項目を通常の関数適用
`list_item info body` に落とす。深さや番号は構文上の兄弟関係から得るレコードの値で、
本文は既存の行内文書の計算である。型検査と実行は同じレコードを使う。
組版時に番号を印刷してから本文の範囲を原稿に対応付ける。継続行の字下げは文字の範囲に含めない。
エディタは宣言に対応する推論済みの型をシンボルに付け、参照と補完で共有する。
核の計算規則と Lean の定理は変更していない。今回の検査範囲は実装と出力の回帰である。

## 再現

TeX の書体を `kpsewhich` で探せる環境で実行する。章の検査には pypdf と MuPDF が必要。
ブラウザの検査には Playground の開発依存と Wasm のビルド環境を使う。

```sh
cargo test -p yu-syntax --lib
cargo test -p yu-core --features syntax,pdf --test editor --test editor_members --test yumark_chapters --example math_pdf --example yumark_canvas
YUMARK_LIST_FONT="$(kpsewhich HaranoAjiMincho-Regular.otf)" cargo test -p yu-core --features syntax,pdf --example math_pdf list_ -- --include-ignored
cargo test -p yulang-lsp
cargo build --release --locked -p yu-core --features pdf,syntax --bin yulang --example math_pdf --example yumark_canvas -p yulang-lsp --bin yulang-lsp
bin="${CARGO_TARGET_DIR:-target}/release"
python3 -B tools/census/yumark_article_chapters.py "$bin/examples/math_pdf"
python3 -B tools/census/yulang_lsp.py "$bin/yulang-lsp" --formulas
npm --prefix web/playground run build
npm --prefix web/playground test
```
