# 標準 Beamer と amsart の配置（2026-12-21）

原本の座標や改ページを Yumark に渡さない。比較用の TeX と Yumark を別々に組み、
mutool の stext でページの左上から測った文字の座標を PDF ポイント（bp）で比較した。
比較時のみ pdfLaTeX を使用する。核の計算や型・effect は変更していない。

## 標準テーマの Beamer

16:9、10 pt と 11 pt の標準サイズ。TeX Live 2025 の beamerouterthemedefault.sty、
beamerbaseframe.sty、size10.clo、size11.clo と実測を参照した。

- タイトルは左右と上に 3 mm の空き、行送りの 7 割の高さの支柱を持つ。
  タイトルのない場合はその場所を本文に使う。本文の最終行は実際の字形の深さを使う。
- 本文末まで収まるかを最小の空きで調べ、数式前後の空きを可能な範囲で自然長まで戻す。
  その残りを本文の上と下に 2 対 3 で置く。フレーム単位で処理し、段階ごとに移動しない。
- 直前の行の末尾に 2 em 足しても式の左端を越えなければ、式の上は 0、
  下は 10 pt 級で 6、11 pt 級で 6.5 とする。通常の空きは 10、11 で最小 5。
  文字サイズや著者指定の最小の空きは縮めない。絶対配置を含む枠は従来の固定起点と
  回り込みを使う。通常の 720 × 405 pt のスライドも移動しない。
- 各サイズで、タイトルの有無と 1〜3 行を組み合わせた 6 枠、式の直前の行が
  短い・長い各 1 枠（各 2 段階）を比較。本文の先頭、タイトル、式の位置などを検査する。
  タイトルのベースラインは 21.057 bp。最初の 6 枠のベースラインの差は最大 0.380 bp、
  段階表示の 2 枠は最大 0.487 bp。両段階に出る測定対象の座標は同一。
- 本文書体、色、装飾、テーマ、複雑な式、明示的な空段落を含む式の直前、
  自動分割のすべてについての一致は保証しない。特に TeX で式の直前に段落を
  終えた場合と、同じ段落で式を始めた場合を現行の描画命令では区別しない。

## 一段組のページ分割

10 pt の標準 amsart とレター判の英文クラスを比較した。組み立てた本文・脚注が収まる場合だけ、
最終ページの残りを末尾の伸びに充てる。段落の分割条件とページ数の優先は維持する。

| 短い段落の総数 | 変更前の各ページ | 変更後と amsart の各ページ |
| ---: | --- | --- |
| 163 | 31, 44, 44, 44 | 36, 48, 48, 31 |
| 103 | 26, 39, 38 | 36, 48, 19 |

表題・著者・概要・節と各段落でページが一致し、ベースラインの差は最大 0.770 bp。
この検査は各段落を 1 行にしてページ分割を独立に調べる。長文の折り返しが一致するという主張ではない。

## 再現

Latin Modern Roman と標準数式・和文書体を含む YUMARK_FONTS を指定し、ルートで実行する。

    cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example yumark_canvas
    release="$(realpath "${CARGO_TARGET_DIR:-target}/release")"
    export PATH="$release:$PATH"
    python3 -B tools/check-yumark-beamer-baselines.py
    python3 -B tools/check-yumark-ams-article.py
    python3 -B tools/check-yumark-ams-pagination.py
    python3 -B tools/check-yumark-beamer.py "${release}/examples/yumark_canvas" "$(command -v yulang)"
    cargo test --locked -p yu-core --features syntax,pdf --lib typeset::pdf::mixed

## 併せて確認した範囲

- cargo fmt --check、cargo xtask check-graph、cargo check --workspace が成功した。
  typeset::pdf::mixed は 41 件成功、3 件は通常の実行対象外。既存の Beamer 移行検査は
  プレビュー、分割、対応表、PPTX の原寸とフォントサイズ、TeX 出力を含む。
- 日英の article、sources、structure の 4 作例は初回高速化前の同版面と最終版で
  PDF がバイト一致した。math_pdf --html でも各原稿を出力できた。
- cargo test --locked -p yu-core --features syntax,pdf --test script_incremental --test yumark_chapters
  は前者が 18 件成功、計測 1 件を除外。後者は 56 件成功、既存の
  table_columns_report_shape_errors_before_indexing_cells が失敗。
  my data = [[]] を table_columns に渡すと、実行時の empty table column より先に
  Branch(Inconsistent) で止まる。変更前の導入済み CLI でも再現した。
  期待値と表・型推論の実装は変更していない。
