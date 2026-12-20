# 数式の移行と初回プレビューの検査

2026-12-21。対象は WSL の編集セッションと、同じコードで作った組版コマンド。

## 初回のコンパイル

[数式 144 個の見本](../../tools/census/yumark_math_edit.py)で、導入済みの
`cc385c87` と [段落の描画コードの共有](../design/yumark-typesetting.md)を含む
`3ae6473e5e` の組版エンジンを比較した。1 コアに固定し、各版 1 回の予熱の後に
順序を入れ替えて 3 組を測った。単位は ms、各欄は中央値（最小–最大）。

| 操作 | 更新前 | 更新後 |
| --- | ---: | ---: |
| 初回のコンパイル | 308.34（303.63–323.54） | 191.77（191.49–203.46） |
| 初回の実行 | 39.52（38.06–39.55） | 39.23（37.06–39.97） |
| 初回の行・ページ組み | 1.17（1.12–1.24） | 1.16（1.13–1.17） |
| 初回のビルド要求から 2 ページの取得まで | 356.62（350.97–371.81） | 241.25（240.33–249.97） |
| 本文の編集から差分の取得まで | 45.78（45.72–45.86） | 45.36（42.20–46.05） |
| 式の編集から差分の取得まで | 46.21（43.52–51.24） | 44.10（40.68–47.50） |

時刻情報を除いた応答、差分と最後の PDF が一致した。初回は約 32% 短縮した。
編集時の範囲は重なっている。計測に GUI の起動・転送・描画は含まれない。
標準の `paper` で、葉の並びが同じ、埋め込み計算を含まない数式段落に限る。
各段落が読む文字列、式と原稿位置は別々に渡す。描画の結果は再利用しない。
一般の CLI や、任意の原稿での速度差は測っていない。

## 組版と変換

`YUMARK_FONTS` には Latin Modern Math、原ノ味の明朝とゴシック、
Latin Modern Roman 一式、`STIXTwoMath-Regular.otf` を置く。
補助書体の有無にかかわらず標準の花文字は Latin Modern Math で描く。
`scr(A)` の別書体には STIX Two Math を使う。TeX 出力では
`\\mathscr{A}` と `mathrsfs` を使うので、両者の輪郭は一致しない。

[往復の検査](../../tools/check-yumark-notation.py)では次を確認した。

- 入力の 7 式を変換し、固定サイズの囲みを自動サイズへ置き換えた箇所には注記を残す。
- CLI と編集セッションの PDF が一致し、花文字とスクリプト体を異なる書体で埋め込む。
- SVG の送りの差は 1/1000 em を単位として 167。補助書体を外すと該当の 1 式だけが MathML 表示に戻る。
- 短いアクセント、幅に合わせるアクセント、字体と空きが別々の TeX 命令に戻る。

既存の確認を引き継がない。マクロが再定義された場合や一つのトークンを読む命令の
引数境界を保てない場合には原文と理由を残す。変換できた式数は、意味や改行の一致を
人が確認した数とは異なる。数式の描画は既存の値・関数・描画 effect に展開される。
書体の選択、TeX の読み替え、命令共有の同値性は Lean で検証していない。

## 再現

`yulang`、`math_pdf`、`yumark_canvas`、`kyogo`、`tojihimo` を PATH に置いて実行する。

```sh
python3 -B tools/check-yumark-notation.py
python3 -B tools/check-yumark-math-draft.py
python3 -B tools/check-yumark-migration.py
python3 -B tools/check-yumark-beamer.py "$(command -v yumark_canvas)" "$(command -v yulang)"
python3 -B tools/census/yumark_editor.py "$(command -v yumark_canvas)"
taskset -c 2 python3 -B tools/census/yumark_math_edit.py "$before" "$after"
```

`yumark_chapters` は 56 件中 55 件が成功。空の列 `[[]]` を渡す
`table_columns_report_shape_errors_before_indexing_cells` は実行前に
`Branch(Inconsistent)` となる。[変更前の記録](2026-12-20-yumark-math-edit.md)にも同じ失敗がある。

## 追加の確認

- [Beamer の分割検査](../../tools/check-yumark-beamer.py)に、別行式の直後に複数の空行があるときの境界を加えた。指定が終わった後には文字サイズを再開せず、指定の内側で分割したときだけ続きのページで同じサイズを使う。
- 16:9 の一枚を PDF、PPTX、Beamer に書き出し、TeX は pdfLaTeX で再コンパイルした。
  PDF の埋め込み書体と描画を確認した。PowerPoint 実機での表示は未検査。
- STIX Two Math を含めたローカルビルドで、Chromium の Worker が変換原稿からスクリプト体の字形と PDF を返した。
  ビルドは `sh web/playground/scripts/build-preview.sh --no-precompile` を使った。
  配布サーバーや各 OS のパッケージに書体を追加する処理は今回の検査範囲に含めていない。
- `cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` は成功した。
  `yu-core` のライブラリ、`math_pdf`、`tex_draft`、`tex_draft_math`、`yumark_session`、
  `yumark_chapters`、`script_rows` の数式と `script_incremental` の原稿編集を検査した。
  書体を要する `yumark_session` の検査は別途実行した。
