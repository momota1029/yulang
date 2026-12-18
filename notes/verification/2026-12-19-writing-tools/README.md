# 論文の組版、編集支援と速度の検証

[計画とユーザー決定](../../plan/2026-12-19-writing-tools.md)。
開始時点は `ff0fc73e21`。文献の受け手は `34d666328b`、ホストは
`e90e656589`、書誌と作例は `1de04b7f90`。Wasm の出力は `02b7a60c33`、
画面と Playground は `29a217c099`、`10606717ae`。
[コンパイルと VM の計測](speed.md)には比較用のプローブ、入力、全標本と未解決の差を記した。

## 2026-12-19 の到達点

複数章の原稿と外部書誌を使った組版、Playground の縦タブとブラウザ内の PDF 生成・表示・保存、
標準 LSP の診断・定義・型表示・補完・意味による色分けを実際の編集で検査した。
[最後の VM 比較](speed.md#自己代入の実測と区切り)では、二つの原稿の初回と編集時に
一貫した短縮を確認できなかった。高速化の目標は未達である。

残っている診断の例がある。[引用のある原稿](../../../examples/yumark_sources/main.yu)を
書誌と一緒に複製し、`\bib("check")` を `\bib:check;`、`\bib( "check" );` に順に置き換える。
`math_pdf --map --flow` では 3 通りの PDF がバイト単位で一致した。キーだけを `missing` に変えると、
どれも未登録として拒否する。元の表記はキーだけを指すが、後の 2 通りではコマンド全体を指した。
この差は未修正であり、この 2 通りのエディター操作は未検証である。

## 書誌と組版

```sh
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --lib primitive::references
cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters -- --test-threads=2
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
binary="${CARGO_TARGET_DIR:-target}/debug/examples/math_pdf"
python3 -B tools/census/yumark_bibliography.py "$binary" \
  /usr/share/fonts/opentype/asana-math/Asana-Math.otf \
  /usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf \
  /usr/share/fonts/opentype/ipaexfont-gothic/ipaexg.ttf
python3 -B tools/census/yumark_sources.py "$binary"
```

受け手の変更時に script_rows 805 件、書誌の実装後に読み取り 3 件と章の検査 35 件が成功。
[入力例](../../../examples/yumark_sources/)で BibTeX と TOML の標準表示、自作書式、
空文字と欠落、独自形式の読み手を比較した。複数章の原稿では既存の文字列、図表、
脚注、式、ページとリンク先、原稿位置を検査した。書誌だけの変更を反映した PDF と
原稿位置が新規実行と一致した。ファイルの削除、構文エラー、二重登録、引用先の欠落で
直前の成功した PDF と HTML が保たれ、修復後は元の出力に戻った。

核では書誌の変換は文字列二つから不変な文字列リストを作る標準ライブラリ内部の
決定的な演算である。入出力は `resource` の操作が担う。書式関数はレコードの
省略可能な項目と既定値を使い、従来の引用順の計算にキーと表示文を渡す。
書誌デコーダや PDF のバイト列についての Lean 証明は追加していない。
BibTeX の略記と親参照の展開は深さ 32、合わせて 100 万項目を上限とした。
外部形式の全方言や任意の TeX マクロへの対応は検証範囲外。

## Playground と PDF

[ビルドの準備](../../../web/playground/README.md)に加えて Python の pypdf と mutool を使う。

```sh
export CHROMIUM="$(command -v chromium)"
npm ci --prefix web/playground
npm --prefix web/playground run build
npm --prefix web/playground test
sh web/playground/scripts/build-preview.sh --precompile
html="$(realpath "${CARGO_TARGET_DIR:-target}/yumark-preview.html")"
node web/playground/scripts/check-preview.mjs "file://$html"
node web/playground/scripts/check-preview-archive.mjs "$html"
python3 -B tools/census/yumark_browser_pdf.py "$binary" "$html"
sh web/playground/scripts/build-preview.sh --packages
node web/playground/scripts/check-preview-labels.mjs "${CARGO_TARGET_DIR:-target}/yumark-packages.html"
```

Chromium 159.0.8154.58 で通常の実行例 26 件と検索、言語変更、停止、再実行を検査。
本番用の出力をループバックで開き、モードの選択前は組版用のリクエストがなく、
選択後に Wasm 一つと書体三つを読み込むことを検査した。
両方の入力がタブ切替後にも残り、幅 390 px と 1400 px で操作できた。

オフラインの単一 HTML でも章の移動、差分、エラーからの復帰、保存と読込みを検査した。
表示を確定した版の全ページを保持し、PDF はその版の描画命令からボタンを押したときに
生成する。二つの原稿で Chromium から保存した PDF はネイティブの PDF とバイト単位で一致。
文献だけの編集では内容が変化し、下書きを再読込みすると編集後の PDF と一致した。
PDF の URL とダウンロードを検査した。ブラウザ内蔵ビューアの画素比較、他ブラウザ、
GitHub Pages 上の公開、長い文書で増える保持メモリの測定は行っていない。

`fbfeeb49fd` では見本の書式、独自の読み手、読み取りを差し替える handler の
コードをそのまま検査した。オフラインでも BibTeX 版と TOML 版の PDF が一致し、
添付していない `virtual.bib` に handler が応答すると「[1] 規則」「[2] 検算」と表示された。
Chromium から保存した論文の二ページと文献見本の一ページを
`mutool draw -r 82 -o page-%d.png manuscript.pdf` で画像にして目視し、
目次、脚注、番号付き数式、定理、表、図、文献とページ番号を確認した。
本番ビルドの遅延読み込み対象のうち、組版 Wasm と三書体は計 44,954,257 バイト
（圧縮前）。配信経路上の転送量や実機での起動時間は未計測。

### PDF の表示と編集した文献

上の `npm --prefix web/playground test` の [縦タブの操作](../../../web/playground/scripts/check-modes.mjs)
では、幅 1,400、320、390 px で PDF のダイアログを開き、内容が横にはみ出さないこと、
保存と閉じる操作を検査する。幅 390 px の修正前は、ダイアログの表示幅が 266 px、
内容が 279 px で右端のボタンが一部切れていた。修正後の幅はどちらも 300 px。
Chromium で幅 1,260、390、320 px の画面を開いて目視し、内蔵ビューアで実際に
二ページの和文原稿が表示され、狭い画面でも両ボタンを読めることを確認した。
デスクトップ版の表示幅を変更した検査であり、携帯端末の実機検査は行っていない。

[オフライン版とネイティブ版の比較](../../../tools/census/yumark_browser_pdf.py)では、
`refs.bib` の誌名を「検証記録」から「再検証記録」に変更して生成した PDF を、
同じ修正を別のディレクトリで行って新規に組んだ PDF とバイト単位で照合した。
この二つと下書きを復元して出力した PDF が一致し、編集前のものとは異なった。

さらに、[書誌を外に出す手順](../../../examples/yumark_sources/README.md#複数章の論文で和文の書式を保つ)
のとおりに、改ページの論文で結論の章に書式関数を置き、親原稿に `refs.bib` を添付した。
元の `work` 二件を使った二ページの PDF と、外部 BibTeX に移した PDF がバイト単位で一致した。
上の比較ではブラウザから保存した原稿六ファイルをネイティブで組み直し、誌名の変更前と
変更後の両方でブラウザ版と照合する。単一 HTML で保存ファイルを「開く」から読み直し、
「結論」に戻ることと、再出力した PDF の一致も別途確認した。

```sh
folder=$(mktemp -d "$HOME/yumark-paper.XXXXXXXX")
node web/playground/scripts/check-preview-pdf.mjs "$html" "$folder"
cmp "$folder/article.pdf" "$folder/article-bib.pdf"
```

この手順では `$folder/article.yumark.json` に原稿一式が残る。

### 添付した文献の診断から原稿を直す

[文献の読み取り](../../../crates/yu-core/src/recursive/branch/vm/primitive/references.rs)
で判明したエラーには、取得できた場合だけ元の UTF-8 バイト範囲を添える。
TOML は一度解析した表から各項目の値と位置を同時に取り出す。
BibTeX では構文解析器の範囲や重複した項目名、親文献への参照の範囲を使う。
原文の文字境界にならない範囲は渡さない。

核の終端結果は従来どおり中断である。プリミティブが失敗したときに限り、
診断を受け取る組版側に入力と位置を渡せる。言語の値や操作は追加せず、
`run_with_resources` の返り値も変えない。成功した呼び出しのメモに位置は残らない。
[プレビュー](../../../crates/yu-core/examples/math_pdf/preview.rs)は同じ版の同名の資料が
実際に渡した文字列と同一の `Arc` を指している場合だけ移動先を付ける。
診断のために原稿の実行、資料の読み直し、エラー文字列からの位置の復元は行わない。
エラー時にだけ、その位置までの行数を数える。

```sh
cargo test --locked -p yu-core --features syntax --lib recursive::branch::vm::
cargo test --locked -p yu-core --features syntax,pdf --test script_order --test script_text \
  --test script_casts --test script_surface --test union_numbers --test union_program \
  --test union_index --test yumark_chapters --test script_incremental -- --skip paired_edits --test-threads=3
python3 -B tools/census/yumark_sources.py "$binary"
python3 -B tools/census/yumark_browser_pdf.py "$binary" "$html"
```

VM の 54 件と結合テスト 172 件が成功した。時間計測用の一件は除外した。
項目の重複、親文献の欠落、構文の誤り、著者の配列、年の整数変換と範囲外を検査した。
[ブラウザの検査](../../../web/playground/scripts/check-preview-pdf.mjs)では、
日本語と絵文字が手前にある資料でも、別タブから BibTeX の挿入位置、重複名、欠落した
親への参照、TOML の不正な配列を選択できた。PDF はエラー時に無効になり、
選択された `[]` を `2026` に置き換えて再出力した PDF は元の書誌による出力と一致した。
同じ名前と同じ内容でも原稿のハンドラが別に生成した文字列には移動先が付かなかった。

上の手順で作った `article.yumark.json` をオフラインで開き、`refs.bib` の
`journal = notes` を `title = notes` に変更して「結論」に移る。
「refs.bib の 13 行目へ」を押すと重複した `title` だけが選択される。
`journal` と打って保存した PDF は元の `article.pdf` とバイト単位で一致した。
原稿を実行する組版時の診断であり、エディターの静的解析は外部資料を実行時の入力とみなさない。

### 引用キーの診断、補完と一覧への移動

[引用順の計算](../../../lean/Yulang/CitationOrder.lean)の `collect` は初出だけを残す。
`765a5ab858` はその計算を保ち、同じ命令列を読むときに編集用の情報を記録する。
未登録の引用では最初の出現、重複した文献や一覧では二つ目の登録を指す。
実行時の値が原稿の引数と一致し、エスケープを含まない文字列ならキーだけを選択する。
式から作ったキーの診断は式全体を示す。原稿位置を付けて実行したネイティブ版でも
ファイル名と UTF-8 のバイト範囲を返す。

[プレビューの索引](../../../crates/yu-core/examples/math_pdf/bibliography/index.rs)には
同じキーを使った箇所をすべて登録し、各文献について一覧の出力位置と著者の書式による
先頭 96 文字までを持つ。未引用の文献も候補に含める。F12 の移動先は原稿で一覧を出した
呼び出しであり、同名のキーから外部ファイルを推測しない。PDF の成功版とは別に、
現在の版の登録が完了した場合だけ使う。未登録キーの検出時にはすでに登録が完了している。
資料の読み取りに失敗した場合や一覧が重複した場合に前の版の候補は使わない。
補完や移動のために原稿の再実行やファイルの再読込は行わない。原稿を実行しない
標準 LSP にはこの情報を渡さない。核の意味と Lean の対象は変わらない。

Wasm では引用 c 件、文献 w 件につき、平衡木への挿入に O(c log(c+1) + w log(w+1)) 回の
比較を追加する。保持量はキー、ファイル名、表示文の先頭と位置の合計に比例する。
候補は前方一致する範囲だけを列挙する。ネイティブ版では索引を作らない。
[速度の記録](speed.md)はこの索引の追加前のものである。

```sh
cargo test --locked -p yu-core --features syntax,pdf --example math_pdf
node web/playground/scripts/check-preview-archive.mjs "$html"
python3 -B tools/census/yumark_browser_pdf.py "$binary" "$html"
```

`math_pdf` の 15 件と冒頭の書誌・資料の検査を実行した。未登録キーのバイト範囲、
重複した文献、同じ文献の再引用、補助平面文字を含むキーの途中の補完を検査した。
[編集操作](../../../web/playground/scripts/check-inspection.mjs)では「方法」の `check` を
`ch-📚` に変え、エラー欄からその文字列を選び、補完で戻してから F12 で「結論」の
`\books()` へ移動する。単一 HTML を Chromium で幅 1,360 px と 390 px で開き、
キーと文献が同時に読めることも目視した。

六ファイルの論文では [添付の編集](../../../web/playground/scripts/check-preview-pdf.mjs)で
`refs.bib` の `check` を `check-new:2026` に変更した。未登録の引用を指す診断から補完を開くと
改名後の候補が一つだけ現れ、変更後の誌名が表示された。選択して直した PDF は、
同じ変更を別途行ったネイティブの出力と一致した。キーだけの改名前後でもバイト列が一致した。

### 添付資料の編集とキーの検索

`893f730989` の[資料の構文解析](../../../crates/yu-core/examples/math_pdf/bibliography/attachment.rs)
と [Worker](../../../web/playground/preview/worker.js) は、開いた原稿セット内の
BibTeX と TOML だけを対象とする。BibTeX は略記や親参照を展開する前のキーを取得し、
`@string` や `@xdata` を文献の候補から外す。TOML は表名を復号して照合し、
選択範囲は引用符やエスケープを含む入力時の表記を保つ。検索では実際の出典を推定しない。
原稿やハンドラを実行せず、核の値と診断、組版済みのページ、標準 LSP は変えない。

開いた資料を入力の休止時に色分けし、Shift+F12 または空の `\bib("")` での
Ctrl+Space で添付資料を検索する。対象の資料だけを Worker へ渡し、同じ版の間は
ファイル名ごとに構文解析の結果を共有する。新しい版では破棄する。
資料の長さ n、位置を持つ項目数 m に対し、構文解析後に最大 O(m log m) 回の比較で
位置を並べ、O(n) で行番号と UTF-16 の位置を得る。索引にはキー、位置、色分け用の
区間を保持する。検索は対象の全キーを走査する。空欄の候補は重複を除いてキー順に並べる。
各キーを一度表示した後は、矢印キーの操作で直前と移動先の選択だけを更新する。

上記の `cargo test --locked -p yu-core --features syntax,pdf --example math_pdf` で
17 件が成功した。再現には「Playground と PDF」のビルド・検査手順を使う。
[単一 HTML の操作](../../../web/playground/scripts/check-preview-pdf.mjs)では以下を検査する。

- 自作の書式を使った論文で `check-new:2026` の位置から Shift+F12 で BibTeX の
  同じキーを選択し、元の章に戻って F12 で一覧に移動する。
- 二つの資料に `check` があるとき、空欄の補完では一候補、検索では二箇所になる。
  直前の行に和文と絵文字を追加し、キーボードで TOML、クリックで BibTeX に移動する。
- ハンドラで文献を与え、添付した BibTeX を壊した場合は、そのファイル名を知らせる。
  修正前の位置を表示せず、TOML の候補から選べる。資料がない場合も Enter で原稿を変えない。

幅 1,360 px と 390 px で引用箇所と候補が同時に見え、資料に移動すると文献キーが
選択されることを Chromium で目視した。上記の六ファイルの論文に refs.toml も追加して
「方法」で保存した。添付資料の編集でエラーを起こしてから保存ファイルを開き直し、
七ファイルが復元され、出力した PDF が元の二ページの論文とバイト単位で一致した。
携帯端末の実機での操作と、大規模な文献一覧の計測は行っていない。

## 言語サーバーと色分け

`35de818540` と `250e2e53c3` の解析を、stdio の [yulang-lsp](../../../apps/yulang-lsp/README.md)
と [Playground](../../../web/playground/README.md) で共用する。通常のコンパイル結果を
観察し、構文木上の宣言と元の位置を対応させる。解析だけでは VM やホストの
操作を呼び出さず、核の値、型、効果を追加しない。Yumark のプレビューの色分けは
`0faf54d751` で開いたタブの構文とローカル宣言の解析に限った。

```sh
cargo test --locked -p yu-core --features syntax,pdf --test editor -- --test-threads=1
cargo test --locked -p yulang-lsp
cargo build --locked -p yulang-lsp
python3 -B tools/census/yulang_lsp.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp"
python3 -B tools/census/yulang_nvim.py "${CARGO_TARGET_DIR:-target}/debug/yulang-lsp"
cargo test --locked -p yu-core --features syntax,pdf --test script_reexports --test script_modules -- --test-threads=2
```

解析 4 件、UTF-16 変換 1 件と実プロセスの検査が成功。日本語と 🦋 を含む CRLF の
入力で部分編集、診断と回復、定義への移動、型表示、補完、意味に応じた色分け、
版の逆転と終了を検査した。`examples/yumark_packages/main.yu` の前方参照から
`method.yu` の式へ移動できた。子の修正による診断の解除と、開いた子の定義を
移したあとの親からのジャンプを検査した（`d408360a44`）。
Chromium でもエディターへの入力、F12、Ctrl+Space、診断からの回復を検査し、
Yumark では地の文の my と use が予約語扱いされないことを確認した。

[Neovim の操作](../../../tools/census/yulang_nvim.py)は Neovim 0.11.6 と pynvim で確認した。
設定とプラグインを外して実プロセスをヘッドレスで開き、型エラーの編集と undo、
補完メニューの確定、ホバー、意味による色分け、日本語と補助平面文字を含む CRLF の
保存を検査した。実原稿では `\method::walk;` を `\method::w;` に短縮して補完し、
和文を含む行全体が一致すること、同じ位置から子の式へ移動できることを確認した。

修飾名の補完要求を受けたときだけ、末尾に仮の識別子を挿入した原稿をリンクする。
候補は仕様 2.2–4 の値の可視性を判定する通常の名前解決から得る。
仮の木で型推論や実行は行わず、診断や定義位置には元の版を使う。核の項は変わらない。
再公開の検査 10 件とモジュールの検査 52 件が成功し、Chromium のコード欄でも
空の末尾と入力途中の末尾から補完できた。

ブラウザの Yumark 欄では、[通常のサイトとオフライン共通の操作](../../../web/playground/scripts/check-inspection.mjs)
で `experiment.yu` の定義の前に和文と 🦋 の一行を挿入した。
`method.yu` から `experiment::res` を補完し、未保存の定義の位置へ移れた。
[数式の検査](../../../web/playground/scripts/check-preview-labels.mjs)では
`\method::w;` と、すでに `walk` があるときの `w` の直後から補完した。
いずれも前後の本文が一致し、F12 で `method.yu` の `$$:walk` の名前全体を選択できた。
版・タブ・選択範囲が変われば応答を捨てる。明示した操作のときだけ開いている
原稿のテキストを Worker に送り、名前と位置を調べる。資料の読み出しや原稿の実行は行わない。
修飾名の補完は編集中のファイルを入口とし、定義への移動は親原稿を入口とする。

標準 LSP は保存済みの子を親の解析に使う。編集中で内容が異なる子への移動を抑止し、
子を保存した時点で読み込み元を再解析する。未保存の子を親に反映した一括解析、
標準ライブラリ全体の補完、他の GUI エディターとの接続は未検証。
構文エラーからの回復時は型や定義が得られない場合がある。

### 章を新しく保存したときの診断と定義

`2380032f7f` では、解析できた子だけを保存時の再解析の対象としていた。
見つからなかった章を作っても親の診断が残り、同名の候補が増えても古い定義へ移動できた。
`eeb80d7603` では[モジュール探索](../../../crates/yu-core/src/effect/nominal/syntax/modules/files.rs)が
ディスク上の有無を調べたパスを、間接参照分も含めて親の解析ごとに記録する。
[仕様 2.3](../../../spec/02-declarations.md) の候補は一つの探索につき最大四つ。
追加のファイル操作はない。パスを集合に保存する費用はその長さに依存する。
`didSave` を受けると、開いている他の原稿ごとに集合を一度調べ、該当する原稿だけを
編集中の本文と元の版番号のまま再解析する。メモリ内で閉じた原稿セットでは収集せず、
解析の JSON にも含めない。外部での削除の監視や、未保存の子を使った親の再解析は行わない。

- [stdio](../../../tools/census/yulang_lsp.py) で親と途中のモジュールを開いたまま
  `part/late/mod.yu` を作って保存すると、両方の診断が消え、定義と使用箇所を取得できる。
  同じ内容の `late.yu` を作って保存すると `Conflict` となり、古い定義と使用箇所は返さない。
  余分なファイルの削除後、残った子を再保存すると復旧する。
- [Neovim](../../../tools/census/yulang_nvim.py) で方眼紙の論文の `main.yu` だけを開き、
  `Missing` を確認する。`method.yu` を新規に保存し、親バッファの変更番号を保ったまま
  診断が消え、本文の `\method::walk` から子の式に移動できた。
- [FileSearch.select_congr](../../../lean/Yulang/FileSearch.lean) は全候補についてファイルの有無が
  一致すれば選択結果が同じになるという補題。ファイルの中身、入出力の失敗、Rust の実装や
  LSP のイベント処理は証明の対象外。下の単独の公理検査では `propext` のみに依存した。

```sh
cargo test --locked -p yu-core --features syntax,pdf --test editor --test script_modules \
  --test script_imports --test script_reexports --test yumark_chapters --test script_incremental -- --test-threads=2
cargo test --locked -p yulang-lsp
cargo build --locked --release -p yulang-lsp
server="${CARGO_TARGET_DIR:-target}/release/yulang-lsp"
python3 -B tools/census/yulang_lsp.py "$server" --formulas
python3 -B tools/census/yulang_nvim.py "$server"
(
  cd lean
  lake build --wfail Yulang.FileSearch
  printf '%s\n' 'import Yulang.FileSearch' '#print axioms Yulang.FileSearch.select_congr' |
    lake env lean --trust=0 --stdin
)
```

六つの結合テストで 131 件と LSP の単体 2 件が成功し、計測用 1 件を除外した。
リリース版で両クライアントの検査と別行式 100 個の編集・取り消しが成功した。
[Playground と PDF](#playground-と-pdf) のビルドと `npm --prefix web/playground test` も成功した。

### LSP から引用と宣言を検索する

`0671a12500` の標準 LSP で [本文と資料](../../../examples/yumark_sources/)を開くと、
`refs.bib` に構文エラー、`refs.toml` に未定義名が出た。引用の途中では見出し名が補完された。
`7b7803ad6f` の[資料の読み取り](../../../crates/yu-core/src/effect/nominal/syntax/script/editor/attachment.rs)
をブラウザと標準 LSP で共有し、[参照検索](../../../apps/yulang-lsp/src/workspace/references.rs)
では通常の宣言と文献の一致を区別する。原稿の実行や新しいファイルの探索は行わず、
同じディレクトリで開いた文献だけから候補を集める。核の計算や型に変更はない。

上の `editor` 11 件、サーバーの位置変換 2 件、標準入出力と Neovim 0.11.6 の検査に成功した。
`cargo test --locked -p yu-core --features syntax,pdf --example math_pdf` の 17 件と
Playground と PDF の手順でも、資料の検索、保存と復元、ネイティブ版との出力一致を確認した。

- 標準入出力では同じキーを持つ二資料、同名の見出し、別のディレクトリ、空の引用、
  TOML の引用符とエスケープ、和文、補助平面、CRLF、古い版、構文の修復と閉じた資料を検査した。
  通常の名前では子の修正前後で参照先が一致する版だけを返すことを確かめた。
- Neovim では `refs.bib` の `check` を `checknew` に変え、本文で `che` まで入力して
  未保存のキーを補完した。参照一覧で本文の列を検査し、資料の 3 行目のキーへ移動した。
  両ファイルともディスク上の内容は元のままだった。

解析時は原稿の既存のトークン走査で引用範囲を収集し、カーソル位置を二分探索する。
添付資料は解析時に項目位置を原文順に整列する。検索時には開いた文献のキーや本文の引用を、
通常の参照検索では対応する版のトークンを走査する。実行時に選ばれる出典の決定、
複数ディレクトリの一括検索、他の LSP クライアントの検証は範囲外である。

### 長い前置部と本文の編集

`c151014348` の release 版で [100 式の原稿](speed.md#レコードの同じ項目を伝えるときに頂点番号だけを積む)
を開いた。デバッグ版で入れ子の上限に達した 579 行目では、`cells[k+1]` の `cells`
に `cells: list int` が表示され、560 行目の仮引数の位置へ移動できた。本文の 51 番目の
式で `x` を `y` に変え、再び `x` に戻した。三つの版で診断は空で、型の表示と定義位置が
一致した。この型は原稿に書かれた注釈である。デバッグ版の再帰の上限は変更していない。
同じ release 版で Neovim の操作も成功した。

```sh
cargo build --locked --release -p yulang-lsp
server="${CARGO_TARGET_DIR:-target}/release/yulang-lsp"
python3 -B tools/census/yulang_lsp.py "$server" --formulas
python3 -B tools/census/yulang_nvim.py "$server"
```

### 構文エラーが複数あるとき

`845c675468` では、最初に構文エラーを検出したファイルについて、
[解析器がすでに返す診断](../../../crates/yu-syntax/src/full_parse.rs)を原文順に渡す。
構文を再解析せず、同じ位置の閉じ括弧の不足も個別に保持する。
CLI の診断の優先順位と核の項は変わらない。名前と型の診断は先頭の一件まで。

上の言語サーバーの手順で、共通の解析 6 件、位置変換 2 件と標準入出力の検査が成功した。
和文と 🦋 を含む CRLF の原稿で、余分な `]` と末尾に足りない `)`、`]` を報告し、
修正すると三件から一件、零件になる。保存済みの子ファイルでも同じ三件が子の位置に出る。
Neovim で別の行に余分な括弧を二つ入力し、両方の表示位置と undo による解除を検査した。

`04397f9d65` の Playground のコード欄では、複数ある診断を下端から順にたどれる。
上の `npm --prefix web/playground test` で Chromium の選択範囲、挿入位置と
一周したときの選択を確認した。文字列を追加せず、着色対象の間にある約物にも印を付ける。
トークンと診断はともに原文順のため、二つの列を一方向に読み進める。
LSP は診断が複数あれば端点を整列し、同じ行の先頭を何度も変換せずに UTF-16 の列を求める。
端点の表の大きさは異なる位置の数に比例する。

## 実行系と共通の検査

```sh
cargo test --locked -p yu-core --features syntax,pdf --lib -- \
  recursive::branch::compile:: recursive::branch::infer:: recursive::branch::vm:: \
  syntax::script::document:: --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test script_modules --test script_rows -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test cli_input --test script_shape_diagnostics --test script_modules --test script_reexports --test script_surface -- --test-threads=2
cargo check --locked -p yu-core --no-default-features
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
```

最初のライブラリ検査 70 件、モジュール 52 件、行推論 805 件とビルド検査が成功した。
同じ原稿セット内で埋め込み先だけを変更する場合、リストの値を添字と同じ場所に
書く場合、範囲外の読み取りと木構造への退避を含む。
[グラフと単項命令の変更後の出力照合と対象の Lean 検査](speed.md#閉じた初期値と-vm-の単項命令)に続き、
`04397f9d65` で CLI・診断・モジュールなどの 108 件とビルド検査、Wasm と Chromium の
検査が成功した。オフライン版も再構築し、二つの原稿で PDF がネイティブ版と一致した。
リポジトリの全テストと Lean 全体の公理監査は行っていない。

### 開いたモジュールと書きかけのコマンド

`8d03e96c1e` の標準 LSP では、改ページの論文の `\contents()` の名前を `conte` に
短縮して補完しても候補がなかった。現在は [文書の補完](../../../crates/yu-core/src/effect/nominal/syntax/script/editor/completion.rs)
を明示的に要求したとき、原稿で開いたモジュールと親のスコープを [通常の名前解決](../../../crates/yu-core/src/effect/nominal/syntax/modules/imports.rs)
で調べる。候補は名前で選び、引数の型や効果による絞り込みは行わない。
ブラウザの章では `main.yu` を入口とし、開いた原稿セット内で編集中の章だけ仮の構文木を使う。
標準 LSP は引き続き現在のファイルを入口とする。

補完専用のコピーで名前より後の構文診断がすべて一意な閉じ括弧の不足なら、
診断順にその位置に補って一回だけ再解析する。角括弧と波括弧も対象とする。
このコピーから元の原稿に戻すのは候補の綴りだけであり、診断や位置を転記しない。
解析器、核の項と実行系の扱いは変わらない。入力一回ごとの色分けにはこの探索を加えない。

上の言語サーバーと Playground の手順で、共通の解析八件、標準入出力と Neovim の操作、
通常のブラウザ、組版モード、単一 HTML で検査した。別名、除外、非公開、曖昧な名前、
和文と補助平面文字に続く後置形、同じ位置で二つの括弧が足りない場合を含む。
Neovim では `\titl:` の候補を確定して元の和文の表題に戻した。ブラウザでは
`\conte(` から名前だけを補っても PDF を保存できず、閉じ括弧を戻すと出力が再び可能になった。
子の章では親が開く `proof` を補い、本文と引数が元の原稿に一致した。

### 描画関数を通る診断と補完での修正

親原稿と子の章にそれぞれ `\unknown;`、`\unknown()`、`本文 🦋\unknown{abc}`、
`\theorem{\unknown()}`、`\proof{\unknown()}` と `\unknown(1)` を書いて比較した。
`f33e527a40` では親の六例がすべて `write_article` に渡した `manuscript::get()` を
指し、子の証明内では行末に空の範囲が出た。`18165ba1b5` 後は十二例とも
元のファイルの `unknown` 七文字を指す。

[文書の位置を保つ処理](../../../crates/yu-core/src/effect/nominal/syntax/script/origin.rs)は
原稿内で位置が決まった診断に、その版の識別子を付ける。ライブラリ呼出しを抜けるとき、
すでにファイルが確定した診断は位置も保つ。外部に返すときだけ親原稿の識別子を外し、
従来どおり親では `source` を空にする。正常時には原文の参照を共有する。
差分編集で構文木だけを保持しているときは、この診断の版を作るために一度原文を復元する。
変更は診断に限り、核の項、効果の順序、公開する診断の型は変わらない。

```sh
cargo test --locked -p yu-core --features syntax,pdf \
  --test script_docs --test script_errors --test script_apply --test script_modules \
  --test script_reexports --test script_file_at --test script_incremental \
  --test script_shape_diagnostics --test script_surface --test yumark_chapters \
  --test editor --test script_rows -- --test-threads=2
```

上の 994 件が成功した。計測用の `paired_edits` は除外した。範囲指定で名前を
書き換えて失敗した場合、直前の成功した版を保持することも検査した。
言語サーバーの手順で `和文🦋\proof{本文\unknown()}` の UTF-16 の列と
修正後の診断の解除を標準入出力で検査し、Neovim の操作も再確認した。

`f2ce13db85` と `18eafbbaac` では [ブラウザでの検査](../../../web/playground/scripts/check-inspection.mjs)
に原稿の修正を加えた。本番用の Playground とオフラインの単一 HTML で、別のタブに
移ってからエラー欄を押しても親と子の正しい七文字を選択し、修正すると PDF を保存できた。
位置を持たない資料の読み出し失敗には移動ボタンを出さない。候補を開いている間だけ
着色用の要素で名前の位置を調べる。`\conte()` から `\contents()` に戻すとき、
通常の幅では名前の下、幅 320 px の画面の入力欄の下端では名前の上に候補が出た。
上のブラウザと PDF の手順で、文献変更と復元を含めネイティブ出力との一致を再確認した。
