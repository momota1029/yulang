# 三章の和文論文を組む

2026-12-18。[計画](../plan/yumark.md)のうち、和文の版面・数式の標準ライブラリ化、
章をまたぐ参照と目次、編集後の再実行を検査した。[従来の一段・二段の検算](yumark-article/README.md)は
固定した比較用の原稿として残している。

以下の件数と時間は `55143836cf` 時点の原稿に対する記録である。
その後の[定理・証明・図表・文献を含む版](2026-12-18-yumark-article-experiment.md)も同じ手順で出力できる。

## 論文を出力する

[親原稿](../../examples/yumark_article/main.yu)で描画規約、数式を含む組版、
和文の体裁を開き、`write_article (manuscript::get())` で出力する。題名、著者、要旨、
目次は親に一度だけ書く。本文の各ファイルは `emit (manuscript::get())` で
`...` 以降の原稿を送る。実際に並ぶ順は、親の次の三行で決まる。

```text
\embed mod introduction
\embed mod method
\embed mod conclusion
```

[導入](../../examples/yumark_article/introduction.yu)の `\ref:costall;` は
[費用の計算](../../examples/yumark_article/method.yu)にある総和の式を指す。
[結論](../../examples/yumark_article/conclusion.yu)の `\ref:rule;` は導入の見出しを指す。
章ファイルと節は別の単位で、二番目のファイルには二つの見出しがある。

リポジトリのルートで次を実行する。PDF には TeX Live の `kpsewhich` で取得できる
STIX Two Math、原ノ味明朝、原ノ味ゴシックを使う。HTML はフォントの引数を必要としない。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
src=examples/yumark_article/main.yu
out="${CARGO_TARGET_DIR:-target}/yumark-article-chapters"
mkdir -p "$out"
"$bin" --html "$src" "$out/article.html"
symbols='𝑎𝑏𝑐𝑑𝑒𝑓𝑔ℎ𝑖𝑗𝑘𝑙𝑚𝑛𝑜𝑝𝑞𝑟𝑠𝑡𝑢𝑣𝑤𝑥𝑦𝑧+−=0123456789√()×,⋅≤≥→∑∫C'
math="$(kpsewhich STIXTwoMath-Regular.otf)"
body="$(kpsewhich HaranoAjiMincho-Regular.otf)"
gothic="$(kpsewhich HaranoAjiGothic-Medium.otf)"
"$bin" --map --flow "$src" "$out/article.pdf" "$symbols" "$math" "$body" \
    --body "$gothic" > "$out/article.json"
```

同じプロセスで編集を続ける場合は、どちらの形式でも `"$bin"` の直後に
`--session` を挿入し、標準入力に `build` を一行ずつ送る。一行の JSON の
`ok` が成否、`reused` がコードの再利用、`reused_paragraphs` が印刷時に
再利用した段落数を表す。各回の出力は同じファイルに書く。
HTML の `data-source` と位置表の `source` は UTF-8 のバイト範囲。
章の位置には HTML では入口からの相対パスを `data-file` に、位置表では
各項目の `file` に読込時のパスを添える。省略時は親の原稿を指す。

## 一括実行との照合

[検査](../../tools/census/yumark_article_chapters.py)には Python 3、pypdf、
MuPDF の `mutool` を使う。各ファイルのコピーを一時ディレクトリで編集する。

```sh
python3 -B tools/census/yumark_article_chapters.py "$bin"
python3 -B tools/census/yumark_session.py "$bin" "$math" "$body" "$gothic"
python3 -B tools/census/yumark_article.py "$bin"
```

三章の各版で、HTML と PDF はそれぞれ一括実行とバイト単位で一致し、位置表の JSON
も一致した。HTML のリンクと PDF の移動先を調べ、目次の順序、ページ番号、式への
前方参照と見出しへの後方参照を照合した。参照先を消すと両形式で失敗し、直前の
出力ファイルは変わらなかった。

| 二番目の章の編集 | 式への参照 | 目次の項目数 | コードの再利用 | 印刷で再利用した段落数 |
| --- | --- | ---: | --- | ---: |
| 初版 | 式(2.1) | 4 | なし | 0 |
| 別行式の `1^2` を `1^3` に変更 | 式(2.1) | 4 | あり | 27 |
| 費用の定義の前に「準備」を挿入 | 式(3.1) | 5 | なし | 11 |

旧版の一段用の本文を新しいプリアンブルでも単一ファイルとして組み、PDF のバイト列と、
元のソース位置を除いた HTML が旧版と一致することも別途確認した。旧版の一段・二段の
版面検査、書体の差し替えや外部モジュールの変更を含む既存のセッション検査も通過した。
新しい標準の和文見本は A4 横書き一段である。

## 一文字編集の時間

計測の目的は、全ファイルを読み直して解決した後でもコードの再利用に効果があるかを
判断すること。4 ファイル計 2,987 バイト、数式を含む本文三章、出力は A4 二ページ。
比較元 `6e8a2f8eef` は標準モジュールと章ごとの位置情報までを含む。
比較先は `72291802c5`。Linux x86-64、Intel Core i7-12700、rustc 1.100.1、
上記の release ビルドとフォントを共通にした。それぞれのバイナリを別の場所に保存し、
次を実行した。

```sh
timeout 90 python3 -B tools/census/yumark_article_chapters.py "$after" --before "$before"
```

各版の `math_pdf --session --timings --map --flow` を一つずつ起動。
初版で一回予熱し、`1^2` と `1^3` を往復する三組で先後を交互にした。
各組で PDF と位置表の一致を照合した。計測は二起動、約 1.00 秒。
合計は各リクエスト内の各区間の和で、起動、応答後の解放、計測結果の表示を含まない。

| 区間 | 変更前の中央値（最小〜最大、ms） | 変更後の中央値（最小〜最大、ms） |
| --- | ---: | ---: |
| コンパイル | 149.09（125.27〜160.31） | 1.37（1.36〜1.38） |
| VM 実行 | 13.01（12.36〜13.07） | 12.81（11.78〜14.76） |
| PDF 書き出しを含む合計 | 173.77（147.55〜183.95） | 23.75（22.91〜26.31） |

ファイル探索、章の構文解析、名前の解決、手順の比較は各回行う。比較する情報量は
原稿と依存ファイルの大きさに応じて増える。形が同じ場合は型推論とコード生成を省けた。
VM は毎回実行し、その時間差は今回のばらつきの範囲にある。初回、節の挿入時、
HTML 出力、多数の章がある本の速度は測定していない。

## 回帰検査と核

次の二つのテストコマンドで 128 件と 38 件が成功した。計測用の 12 件は
`ignored` のままにした。Rust のワークスペース全体のテストは実行していない。

```sh
cargo test --locked -p yu-core --features syntax,pdf --example math_pdf \
  --test script_docs --test script_blocks --test script_modules --test script_imports \
  --test script_reexports --test script_surface --test script_incremental \
  --test yumark_chapters -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  'syntax::script::document::' 'syntax::script::manuscript::' \
  'syntax::script::rows::incremental::' 'syntax::yumark::' --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --workspace
```

下三つの検査も通過した。`lean/` で `lake build --wfail` と
`lake env lean --trust=0 Audit.lean` および
[Lean CI](../../.github/workflows/lean.yml) の実行例 24 本を確認した。
[rebind_files](../../lean/Yulang/ManuscriptEdits.lean) の公理は
`propext` と `Quot.sound`。各ファイルの固定部と手順の形が等しいことを前提に、
新しい入力を入れた列が新しい原稿の列と一致することを扱う。
Rust のキー抽出や PDF の一致は上の実行検査で確かめた。
