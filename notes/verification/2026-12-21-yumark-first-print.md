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

## 標準ライブラリと初回描画の再計測

変更前は `064a7b419b`、最終版は `ded8e00da4`。前節の 163 段落、同じ CPU と書体、同じ原稿生成手順を使った。毎回別のプロセスと新規出力先で、ファイルキャッシュは維持した。Rust 1.100.1、Typst 0.15.1。ネイティブ版のビルドは次のとおり。

    cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf

- `0983866850` で標準の演算子環境を使い、同梱の Yumark 17 モジュールをビルド時に解析する。ソースと木の対応は同じビルドの内部だけで完結する。初回の読み込みは使うモジュールの節点とトークンの数に比例し、以後は既存の OnceLock を使う。独自の prelude と Wasm は従来の解析を通る。構文木の格納量は最終版で 290,600 バイト、CLI は 22,231,896 から 22,548,720 バイトに増えた。
- `ded8e00da4` で用紙の既定値と本文に対する write_part の展開を一か所に集約した。列の連結を避け、本文の添字と出力順を保つ。走査は設定と本文の項目数の和に比例する。
- 核の規則は変えない。名前解決、型検査、命令生成、effect の実行と書体の選択は実行側に残る。二つの変更の寄与は個別に計測していない。

| 組 | 対象 | 実時間の中央値と範囲（ms） | 子プロセス CPU 時間の中央値と範囲（ms） |
| --- | --- | ---: | ---: |
| 1 | 変更前 | 168.99（161.67–186.83） | 168.75（161.46–186.61） |
| 1 | 途中版 | 140.68（132.39–142.60） | 140.47（132.18–142.09） |
| 2 | 最終版 | 137.74（130.78–141.34） | 137.53（130.57–141.10） |
| 2 | Typst | 83.37（82.94–85.22） | 81.99（81.40–83.82） |

各組とも最初に双方を 1 回ずつ起動し、集計から除外した。組 1 は変更前・途中版の順で予熱し、変更前、途中版、途中版、変更前、変更前、途中版の順で測定した。途中版の予熱時のみ `perf record -e cpu-clock:u -F 999` を付けた。途中版では空の用紙設定をリストで扱うと HTML の数式描画で型エラーが出た。最終版では空の設定も rows で渡している。組 2 は追加承認を受け、Typst・最終版の順で予熱し、最終版、Typst、Typst、最終版、最終版、Typst の順で測定した。今回の計測は 8 + 8 起動、予熱を含む実時間の合計は約 2.22 秒。

組 2 の Yumark の所要時間は Typst の 1.65 倍。全回の PDF から本文 001〜163 を順番どおり抽出できた。両者ともレター判 4 ページだが、各ページの段落数は Yumark が 36・48・48・31、Typst が 44・51・51・17 で異なる。数式の多い原稿や差分編集の速度はこの比較から判断できない。

### 回帰検査

- 変更前と最終版で、計測原稿の PDF と作例の出力がバイト単位で一致した。対象は `examples/yumark_<名前>/main.yu`。PDF は article、english、journal、structure、sources、slides、steps、packages、theorem、graphics、HTML は article、journal、slides、sources、TeX は latex。PDF と TeX は `yulang <原稿> -o <出力>`、HTML は `math_pdf --html <原稿> <出力>` を使った。
- `tools/check-yumark-ams-pagination.py` で 163 段落と 103 段落の改ページが amsart と一致した。基線の最大差は 0.770 bp。`tools/check-yumark-beamer-baselines.py` は 10 pt と 11 pt で通り、段階表示の基線の最大差は 0.487 bp。
- `cargo test --locked -p yu-core --features syntax,pdf --lib syntax::prelude::packed` の 2 件が通った。通常解析との構文木と読み込み情報の一致、および独自 prelude での診断を検査した。
- 同じ機能指定で script_incremental は 18 件成功、計測 1 件を除外。yumark_chapters は 57 件成功、1 件失敗。既存の table_columns_report_shape_errors_before_indexing_cells の `my data = [[]]` では、変更前と最終版の両方で `128..148: Branch(Inconsistent)` になり、実行時の空列の診断まで進まない。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、`cargo check --locked --target wasm32-unknown-unknown -p yu-playground` が通った。

### 追加計測　分岐で重複する組版処理をまとめる

`0fa7cdac0e` と、標準ライブラリの `typeset.yu` で原稿の描画、別行数式の行の読取・出力、括弧や二項係数の組み立てを共通化した版を比較した。コンパイラが呼出箇所ごとに展開する処理を減らす。数式の各行と各要素を処理する回数のオーダーは変わらず、描画結果もキャッシュしない。デバッグビルドで標準ライブラリを読み込めるよう、MathML の語の処理では空語や空きを扱った後に次の語へ進み、分岐の深さを減らした。

同じ環境・ビルド設定・163 段落の `article.yu` で、各版を `./base`、`./new` にコピーした。予熱は `taskset -c 8 perf record -q -e cpu-clock:u -F 5999 -o perf.data -- ./base article.yu -o base.pdf` と変更後の通常起動を各 1 回。Python で `os.sched_setaffinity(0, {8})` を設定し、`subprocess.run(["./" + binary, "article.yu", "-o", f"out-{n}.pdf"], check=True)` の前後で `time.monotonic()` と `resource.getrusage(resource.RUSAGE_CHILDREN)` の user + sys の差を読んだ。変更後の予熱を n=0 とし、続けて変更前、後、後、前、前、後の順。予熱込み 8 起動、合計約 1.16 秒。

| 対象 | 実時間の中央値と範囲（ms） | 子プロセス CPU 時間の中央値と範囲（ms） |
| --- | ---: | ---: |
| 変更前 | 140.72（140.26–150.97） | 140.49（140.03–150.71） |
| 変更後 | 124.86（119.74–124.93） | 124.61（119.54–124.72） |

実時間の中央値は約 11% 短縮した。Typst は今回測り直していない。全回の PDF が予熱時の PDF と一致し、上記の作例 15 出力、二項係数・半開区間・複数行と枝番号を組み合わせた原稿の PDF と HTML も変更前とバイト単位で一致した。amsart と Beamer の比較は上記と同じ最大差だった。上記の空列の診断は変更前と同じく未解決。構文木の比較、差分編集、未保存の原稿の復旧、Wasm のコンパイル検査は通った。
