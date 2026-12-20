# 英文原稿の初回組版とコマンド起動の比較（2026-12-21）

毎回プロセスを起動し、原稿の読込から PDF を閉じて終了するまでを測った。差分編集や常駐サーバーの時間は含まない。

- WSL2、Ubuntu 26.04.1、Intel Core i7-12700、CPU 8 に固定。OS のファイルキャッシュは維持。
- Yulang は cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang。数式・本文の書体の探索先に YUMARK_FONTS を指定。
- [amsart の比較用原稿](../../tools/check-yumark-ams-pagination.py)の 163 段落。表題、著者、概要、節、行番号付きの短文。各段落は 1 行で、いずれもレター判 4 ページ。数式主体の原稿・多言語の字形・改行探索の測定ではない。
- 標準ライブラリの paper 型を使う末尾原稿のうち、平文だけの段落が過半数のときだけ、差分編集で用いる列とループを初回にも使う。計画済みの段落を一度数え、本文とソース位置を並べる。出力は毎回生成する。段落数に比例していた平文の命令生成は 1 回となる。見出しや式といった固定部分は元の順に実行する。8 段落と 80 段落で制御命令数が同じことを yumark_chapters の printing_prose_once_shares_code_and_preserves_fixed_blocks で検査した。
- さらに、目次の 3 種の既知の出力と文献項目から、一般の描画関数を 4 箇所重複して展開する処理を除いた。標準ライブラリの記述だけの変更である。いずれも核の effect、評価順、呼出し規則は変更しない。

## 実測

| 対象 | 回数 | 実時間の中央値と範囲（ms） | 子プロセス CPU 時間の中央値と範囲（ms） |
| --- | ---: | ---: | ---: |
| 同じ AMS 版面、改善前 | 2 | 378.43（370.32–386.53） | 378.09（370.12–386.07） |
| 平文ループ | 2 | 223.70（214.93–232.48） | 223.45（214.70–232.19） |
| 平文ループと目次・文献の整理 | 3 | 160.61（160.05–170.24） | 160.38（159.84–170.02） |
| Typst 0.15.1 | 3 | 83.56（80.26–86.41） | 81.73（79.82–84.37） |

最初の二行は同じ版面のまま改善前、平文ループ、平文ループ、改善前の順。ウォームアップ専用の起動はなし。最後の二行は別の組で、Yumark、Typst、Typst、Yumark、Yumark、Typst の順。事前に Typst を 1 回、ループ適用後の Yumark をサンプリング用に 1 回起動した。Yumark の PDF は改善前後でバイト一致。Typst は内容と本文書体を揃えた別の組版規則であり、同一版面ではない。Yumark の最終行は文献用の if の位置を浅くする前、Beamer の式間隔を調整する前の測定値である。

参考として、先に導入済みの CLI と pdfLaTeX（TeX Live 2025/Debian）を各 1 回ずつ起動した。2 段落の CPU 時間は順に 221.51、223.17 ms、163 段落では 372.68、220.43 ms。2 段落のみ YUMARK_FONTS を省略し、インストール先の同一書体を使用した。順は短い方で Yulang が先、長い方で TeX が先。163 段落の Yulang に perf record -e cpu-clock:u -F 999 を付けると、起動後 338 ms にコンパイル中のサンプルがある。初回は構文解析だけを高速化しても全体の差を埋められない。

## 再現条件

空の作業ディレクトリに同じ原稿を作る。以下はリポジトリのルートを ROOT としたときの例。

    import os, runpy
    from pathlib import Path
    template = runpy.run_path(os.environ["ROOT"] + "/tools/check-yumark-ams-pagination.py")
    body = "\n\n".join(f"Row {i:03d} is a short paragraph about intervals." for i in range(1, 164)) + "\n"
    Path("article.yu").write_text(template["YUMARK"] + body)
    Path("ref.tex").write_text(template["TEX"] + body + "\\end{document}\n")
    Path("article.typ").write_text(r'''#set page(paper: "us-letter", margin: (x: 126.67pt, y: 96pt), numbering: "1")
    #set text(font: "Latin Modern Roman", size: 10pt, lang: "en")
    #set par(first-line-indent: 10pt, leading: 5pt, spacing: 5pt, justify: true)
    #align(center)[*NOTES ON INTERVALS* \
    #v(12pt)
    TEMI NARITA]
    #v(12pt)
    #block(inset: (x: 30pt))[Abstract. We describe a map between two intervals.]
    #v(12pt)
    #align(center)[1. Introduction]

    ''' + body)

各回に新しい出力先を使い、Python の os.sched_setaffinity(0, {8}) 後、subprocess.run(check=True) 前後の time.perf_counter_ns と resource.getrusage(resource.RUSAGE_CHILDREN) の user + system 差をミリ秒に換算した。初期の参考値だけはタイムアウト付きの待機のため CPU 時間のみを使った。

    yulang article.yu -o article.pdf
    typst compile --font-path "$YUMARK_FONTS" article.typ article.pdf
    pdflatex -no-shell-escape -interaction=batchmode -halt-on-error ref.tex

計測対象は初期診断 4 起動、平文 4 起動、追加承認分の 8 起動、計 16 起動。計測の実時間は合計 10 秒未満。スタック採取を指定した perf は権限のため 2 回とも対象の起動前に終了し、設定を変えずに命令位置だけを採取した。追加の計測は行っていない。
