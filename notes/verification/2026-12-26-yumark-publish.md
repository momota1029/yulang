# Yulang の配布物からアプリと紙面を公開する

2026-12-26 JST。[見本の実行手順](../../apps/yumark-app/web/README.md)と
[以前のビルド](2026-12-24-yumark-native-web.md)も参照。

## 配布境界

- CLI は、実行ファイルの隣にある `yumark-app` に `web` と `paper` の引数をそのまま渡す。
  `paper` は同じ場所にある `math_pdf` で通常の HTML を組み、入力候補間の差分を重ねる。
  フォント同梱版には書体とライセンスも入る。両アーカイブにサンプルを含め、
  インストーラは同じ版の実行ファイルを設置する。旧版のアーカイブも受け付ける。
- `web --precompute` の出力は初期画面、HTML のテンプレート、ボタンの遷移表である。
  自由入力のある `web` は、初期画面を静的な DOM として生成する。配布版には
  Wasm をビルド時に圧縮して組み込む。共通モジュールとアプリ別の差分は
  既定では操作した時点で読み、`--standalone` では HTML 内に保持する。
- [初期化](../../apps/yumark-app/src/publish/wasm/snapshot.rs)には Rust の `wasmi` を使う。
  ネイティブと Wasm の初期画面を版も含めて比較し、一致しなければ公開しない。
  メモリは標準ページの wasm32 一つ、可変グローバルはスタックポインタ一つとする。
  インポート、開始関数、テーブル変更や受動セグメントの破棄を伴うモジュールを拒否する。
  初期化後はスタックが予約領域の上端まで戻ったことを確かめ、この領域を除く。
  256 バイト単位の差分で隣り合う領域をまとめ、ページ数、位置、長さ、内容を保存する。
- [Wasm の割当て処理](../../crates/yu-core/src/wasm_heap.rs)は、組版プレビューと
  アプリの初期化中に解放する領域をゼロで埋める。再割当て時には古い内容をコピーする。
  圧縮対象の削減が目的であり、ソースや未表示のデータも公開情報として扱う。
  操作時は通常のアロケータに委譲する。
- [Worker](../../apps/yumark-app/web/worker.js)は展開した共通コードをインスタンス化し、
  メモリを同じページ数に広げて差分を書き戻す。以降は画面の版、操作対象の ID、
  編集値を渡す。型検査済みのアプリを再実行し、更新された項目だけを既存の DOM に反映する。
  読み手の環境で Yulang ソースを再コンパイルしない。

[ScreenPublication.Memory](../../lean/Yulang/ScreenPublication.lean) が示すのは、
変更がある全ブロックを記録し復元すると、同じ操作列を与えたときの画面列が一致すること。
線形メモリ以外の状態の一致、空のスタックに残った値を読まないこと、符号化の忠実性を
仮定する。Wasm 命令、アロケータ、圧縮、JavaScript の正しさまでは証明していない。

## 配布ファイルの大きさ

Linux x86_64、Rust 1.100.1 で、`853f7dfa5f` の出力と、
`4db0a6abcc` に今回の変更を載せたフォント同梱版の出力を比べた。
比較元は Wizer と `wasm-bindgen` 0.2.130 を使う従来のビルダーを、
比較先は下記の手順で Wasm を組み込んだ `yumark-app` を使った。
入力は [latency](../../apps/yumark-app/examples/latency.yu)、
[book](../../apps/yumark-app/examples/book.yu)、
[studio](../../apps/yumark-app/examples/studio.yu) である。
最初の 2 件は既定の分割出力、最後は `--standalone` を指定した。
表は配布するファイルのバイト数で、HTTP の圧縮、ヘッダー、通信時間は含まない。
基準点の間に入ったコンパイラの変更も含むため、個々の修正による差は分離していない。

| ファイル | 従来 | 今回 |
| --- | ---: | ---: |
| 共通の JavaScript | 4,878,728 | 3,625,327 |
| latency の初期 HTML | 14,407 | 13,718 |
| latency 固有の JavaScript | 1,325,803 | 246,556 |
| latency の合計 | 6,218,938 | 3,885,601 |
| book の初期 HTML | 14,296 | 13,610 |
| book 固有の JavaScript | 1,354,555 | 261,304 |
| book の合計 | 6,247,579 | 3,900,241 |
| studio の単一 HTML | 6,205,374 | 3,873,967 |

最初の操作までの latency は HTML だけで、操作後の合計は従来より 37.5 % 小さい。
共通ファイルをキャッシュできる同一ディレクトリで latency と book を順に使うと、
2 ページで 7,587,789 バイトから 4,160,515 バイトになる。Wasm の元の長さは
7,655,912 バイトである。JavaScript に格納したデータを復号して、共通モジュールと
初期メモリの差分がビルダー上のバイト列に一致することを latency で確かめた。
ソースビルドで毎回圧縮する場合は共通ファイルが 3,785,423 バイトになる。

## 同じ入力で下限を動かす

[棒グラフと分数の紙面](../../apps/yumark-app/web/paper/threshold.yu)と
自由入力版は、同じ 4 行から 3 件の GET を取り出す。紙面では発行時に全候補を組む。
次の Bash の例は 81 通りで、`threshold.html` は 37,666 バイトだった。外部の JS と
Wasm は使わない。`--precompute` の [variance](../../apps/yumark-app/examples/variance.yu)
は 7,734 バイトである。

```bash
cd "$package"
bin/yulang paper --strip-source --slider "30 ms" share/yulang/examples/paper/threshold.yu \
    threshold.html {0..80}" ms"
```

棒の長さは 41、72、7 ミリ秒である。下限を 41 から 42 に変えると 2/3 から 1/3 に、
合計は 113 から 72 に変わる。上限の 80 では該当件数も合計も 0 になる。

複数候補では [発行処理](../../apps/yumark-app/src/publish/paper/render.rs)が
同梱の `math_pdf --html-series` を一度起動する。候補のラベルは個別の作業ディレクトリに置く。
[組版セッション](../../crates/yu-core/examples/math_pdf/session.rs)は原稿を読み直し、
既存の `ManuscriptSession` が再利用できると判断したときだけ検査済みコードを使い回す。
計算結果は常に作り直す。81 候補を直接組んだときの応答は初回が `reused: false`、
残り 80 回が `reused: true` だった。一件ずつ起動して作った単一 HTML と、
まとめて作った単一 HTML がバイト単位で一致した。これは再利用回数の検査であり、
ビルド時間の短縮率は計測していない。

また、ログの 5 候補、球面の記事とパネルの計 5 候補、面積の 2 候補、
読み込みの仕組みを説明する手元の原稿の 2 候補、
[日照時間](../../examples/yumark_statistics/sunlight/main.yu)の 3 候補について、
結合前の各紙面も通常の `math_pdf --html` と照合した。すべて一致した。
別の組版器を `MATH_PDF` で指定した場合は従来の呼び方を維持し、
球面の記事を旧版の組版器で作って照合した。81 ms を選択肢の途中に入れて集計の
原稿が失敗した場合も、発行済みの HTML は変わらず、操作用の JS は増えなかった。
さらに 3 候補がそれぞれ同じ名前のファイルを新規作成するようにした原稿で、
読み書きが各ディレクトリに閉じ、出来上がった紙面が元の原稿と一致することも確認した。

## 検査と範囲

Linux ではターゲット別のビルド先を作業用ディレクトリに分けた。`runtime` と
`host` はそれぞれの絶対パスである。配布版の作成とブラウザ検査の手順は次のとおり。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo check --locked --target wasm32-unknown-unknown -p yu-core \
    --features syntax,pdf,yu-syntax/playground-stack,preview-cache --example yumark_preview
CARGO_TARGET_DIR="$runtime" RUSTFLAGS="--remap-path-prefix=$HOME=/home --remap-path-prefix=$PWD=/yulang" \
    cargo yumark-web > /dev/null
export CARGO_TARGET_DIR="$host"
export YUMARK_WEB_RUNTIME="$runtime/wasm32-unknown-unknown/yumark-web/examples/yumark_web.wasm"
cargo build --release --locked -p yu-core -p yulang-lsp -p yumark-app \
    --features yu-core/syntax,yu-core/pdf --bin yulang --bin yulang-lsp --bin yumark-app --example math_pdf
scripts/package-release.sh --version local-4db0a6abcc --target x86_64-unknown-linux-gnu \
    --binary "$host/release/yulang" --out "$dist"
scripts/package-release.sh --version local-4db0a6abcc --target x86_64-unknown-linux-gnu \
    --binary "$host/release/yulang" --out "$dist" --fonts "$YUMARK_FONTS"
export MATH_PDF="$host/release/examples/math_pdf"
cargo test --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --test cli_input --test publish -- --test-threads=1
cargo test --release --locked -p yumark-app --features yu-core/pdf -- --test-threads=1
cargo test --release --locked -p yumark-app --features yu-core/pdf \
    --test yumark_web -- --ignored --test-threads=1
```

- `cargo fmt`、依存グラフ、ワークスペース、プレビューの Wasm 向け検査、配布ビルドは成功した。
  実際にはビルド直後に 4 本を同じディレクトリ構成の別の場所にコピーし、
  そのコピーからアーカイブを作成した。`math_pdf` では既存の未使用項目 3 件の警告が出た。
  `actionlint` でリリースのワークフローを、`shellcheck --severity=warning` で変更した
  シェルスクリプトを検査した。
- `cli_input` は 41 件、`yumark-app` の通常の検査は `publish` 4 件を含めて 54 件成功した。
  パイプの読み手を先に閉じても `yulang --help`、`yulang web --help`、`yulang paper --help` の
  いずれも標準エラーが空で、終了コードは 0 であった。
  ネイティブと Wasm に別々の初期画面を渡した
  場合、計算用ファイルを一つも発行しないことも含む。Wasm を組み込まない開発用バイナリでも
  `YULANG_ROOT` を指定してリポジトリの外からビルドし、Chromium、Firefox、WebKit でログを編集した。
- Chromium 159.0.8154.58 で[アプリ](../../apps/yumark-app/web/check.rs)と
  [紙面](../../apps/yumark-app/web/check/paper.rs)、[外部 JS](../../apps/yumark-app/web/check/external.rs)を検査した。アプリは
  JS 無効時の初期表示、オフラインの操作、IME、読み込み中の編集、失敗時の再試行、
  共通ファイルの再利用を含む。紙面は 4 原稿、各 4 候補で、操作欄を隠したボタン版を
  960、375、320 px、スライダー版を 320 px で通常の `math_pdf --html` の画素と照合した。
  分数のドラッグ選択と印刷用の表示も調べた。
  外部 JS では、HTML の応答で同一オリジンのスクリプトとインラインスタイルを許可し、
  Worker に限り Wasm のコンパイルを許可した。選択肢なしの紙面、ボタン、スライダー、
  事前計算した分散のアプリ、自由入力のログ集計が動作した。操作する前に共通コード、
  初期状態、Worker の読込みが発生しないことも確かめた。
- 追加のローカル検査では、従来の紙面 3 件の初期表示を 360、420、960 px で旧版と
  比較し、9 枚の画像が一致した。Firefox 162.0.2 と WebKitGTK 2.52.6 でも `file:` から
  アプリ 4 件、単一ファイルにしたログ集計、紙面 4 件を操作した。3 エンジンで
  `threshold.html` の全 81 候補について、分数の分子と分母、合計、棒の色と線の位置を
  元の 3 件から計算した期待値と照合した。
- 展開後の通常版とフォント同梱版、それに空白を含む一時パスに `scripts/install.sh` で
  設置した通常版で [web-smoke.sh](../../scripts/release/web-smoke.sh) を実行した。
  `PATH` は空のディレクトリだけを指す。両ログ例と[集計表](../../examples/config-file-text/report.yu)の
  HTML エスケープ、ボタンの事前計算、自由入力の生成、
  補助実行ファイルが見つからない場合、同梱版での紙面の生成を検査した。アンインストール後、
  無関係なファイルは残った。共有した検査済みプログラムの読み直しと無効化を LSP と CLI の
  間でも確認した。同梱版で `yumark_blog`、`yumark_article/en`、`portable-slide.yu` の PDF を
  作成し、`pdffonts` で全書体の埋め込みを確認した。さらに探索範囲の記録を追加する
  前後で、3 件とも `pdftotext` で取り出した本文が一致した。
- 最終版の `yu-core` と同じコードで
  `cargo test --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf --example math_pdf -- --include-ignored --nocapture --test-threads=1`
  を実行し、通常は省略される 6 件を含む 154 件が成功した。同梱版の原ノ味明朝、
  STIX Two Math、Latin Modern Math の各ファイルを `YUMARK_LIST_FONT`、`STIX_MATH`、
  `LM_MATH` に指定した。[寸法比較](yumark-amsmath.md) の参照ログも
  `\setmathfont` の `Path` に同梱版のフォルダを指定して作り、`AMS_LOG` と
  `FENCE_LOGS` に渡した。分数と二項係数 14 例、括弧など 18 例を 2 書体で、
  計 50 例の幅、高さ、深さの差の最大値は 0.00752 pt だった。
  LuaLaTeX を使ったのは参照ログの作成だけである。
- 配布用の Linux バイナリには `--target x86_64-unknown-linux-gnu` を明示し、
  Wasm と同じパスの置換も行った。`readelf` で、このマシンの `yulang` と `math_pdf` に
  `GLIBC_2.43` への参照があった。そこで持ち出し用に `x86_64-unknown-linux-musl` も
  ローカルで用意し、4 本とも動的ローダーと共有ライブラリへの依存がないことを確かめた。
  この追加版はリリース用ワークフローの対象に含めていない。
  各配布物と入力を隔離した Linux 環境に渡し、GNU 版には必要な共有ライブラリだけを
  追加した。musl 版では共有ライブラリを一つも使っていない。ネットワーク、ソースツリー、コンパイラ、システムの書体を
  使わずに、集計表、アプリ、紙面、2 件の PDF を作成できた。外部で両 PDF の
  全フォントの埋め込みと抽出テキストの一致も確認した。musl 版から作った 159 候補と
  81 候補の紙面は、それぞれ Windows 版と GNU 版で用意した HTML に一致した。
- 通常版とフォント同梱版を 3 ターゲットで展開し、どの版でも実行ファイルは 4 本、
  作例と入力は 15 ファイルであることを確認した。作例と入力の内容、同梱版の書体と
  ライセンス計 45 ファイルの内容も各ターゲットで一致した。
- Windows x64 では Rust 1.98.1 MSVC と、Linux でビルドした同じ Wasm から 4 本を作成した。
  通常版とフォント同梱版の ZIP を検査した。PowerShell の `install.ps1` と
  `uninstall.ps1` はローカルの通常版を使い、空白と日本語を含む専用の一時パスで
  `-NoModifyPath` を指定して実行した。ユーザーの PATH と無関係なファイルは変わらなかった。
  外部コマンドを探索できない PATH でログ 2 種、HTML の集計表、紙面、アプリを生成した。
  41、42、43 ms の各紙面は独立起動とセッションで一致した。HTML 10 本と JS 3 本は
  Linux で個別に組んだ版とバイト単位で一致し、PDF 2 本の抽出テキストと
  3 書体ずつの埋め込みを検査した。Edge 159.0.4402.78 で 10 ページを操作した。
  別途、球面のパネルを 2〜160 次元、初期値 24 で生成し、42,927 バイトとなった。
  この単一 HTML を Linux の Chromium、Firefox、WebKitGTK に渡し、全 159 候補の
  選択用の文字列、分数の MathML、数式の SVG の存在を検査した。展開中の連続入力、
  最初の紙面への復帰、文字列 `24/25` の選択も検査した。
- `lean/` で `lake build --wfail Fresh.Rule Yulang.ScreenPublication` と
  `lake env lean --trust=0 -DwarningAsError=true` による `#print axioms` を実行した。
  `Memory.read_changes` と `Memory.resume` の公理は `propext`、`Classical.choice`、
  `Quot.sound` の範囲である。`lean/Audit.lean` から Yulang の宣言を検査する `run_cmd` と
  `Fresh.Rule`、`Yulang.ScreenPublication` の `#print axioms` を取り出して同じオプションで実行した。
  `Yulang.ScreenPublication` の非公開宣言を含む 40 宣言が上記の 3 公理の範囲に収まった。
- [ファイル照合](2026-12-26-word-captures.md)の変更を含む同じツリーで、続いて
  `lake build --wfail`（2,715 ジョブ）と `lake env lean --trust=0 Audit.lean` を実行した。
  Yulang の 148,698 宣言、SpecExamples の 41 宣言が上記の 3 公理の範囲に収まった。
  [Lean CI](../../.github/workflows/lean.yml) にある `lake env lean --trust=0 --run` の
  実行例 24 本もすべて成功した。全体の公理監査を通した後も、メモリの復元に関する
  定理の前提と、Rust や JavaScript への対応で未証明の部分は上に記したとおりである。

今回のサイト生成、アーカイブの作成、ローカル検査では Python と Node.js を使っていない。
既存のエディタ拡張やフォントの収集、他のリリース検査を含む CI 一式と macOS 上の動作、
本番サーバーへの公開は検証範囲に含めない。
