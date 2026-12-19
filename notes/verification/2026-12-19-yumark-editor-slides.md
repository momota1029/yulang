# 紙面編集と発表用の出力（2026-12-19）

対象は [Rust のホスト](../../crates/yu-core/src/yumark.rs)、同じ実装を呼ぶ
`yumark_canvas`、[二次ベジエ曲線の二枚](../../examples/yumark_slides/main.yu)。
入力はリポジトリの作例と検査用の短い原稿に限った。

## 再現手順

`YUMARK_FONTS` に原ノ味明朝 Regular、原ノ味角ゴシック Medium、Latin Modern Math のあるディレクトリを指定する。
外部の検査には Python の pypdf、pdftotext、pdfLaTeX、XeLaTeX を使う。

```sh
export YUMARK_LIST_FONT="$YUMARK_FONTS/HaranoAjiMincho-Regular.otf"
cargo fmt --check
cargo xtask check-graph
cargo check --workspace --locked
cargo check --locked -p yu-core --features syntax,pdf,preview-cache --target wasm32-unknown-unknown --example yumark_preview
cargo test --locked -p yu-core --features syntax,pdf --lib -- --include-ignored yumark::renderer:: typeset::pdf::mixed:: script::document::
cargo test --locked -p yu-core --features syntax,pdf --bin yulang -- pptx::
cargo test --locked -p yu-core --features syntax,pdf --test yumark_session --test yumark_chapters -- --include-ignored
cargo build --locked --release -p yu-core --features syntax,pdf --bin yulang --example yumark_canvas
B=${CARGO_TARGET_DIR:-target}/release
python3 -B tools/census/yumark_editor.py "$B/examples/yumark_canvas"
python3 -B tools/census/yumark_latex.py "$B/yulang"
python3 -B tools/census/yumark_slides.py "$B/yulang" "$B/examples/yumark_canvas"
```

整形、依存グラフ、ワークスペース、Wasm の検査が通った。上の Rust の検査は順に
97 件、4 件、50 件、2 件を通過。三つの Python 検査も通過した。VS Code は
`apps/vscode/dist` に今回の実行ファイルと `fonts` を置き、`npm --prefix apps/vscode test` の
4 件を確認した。Wasm はコンパイルまでで、ブラウザー上の操作はこの検査に含めていない。

## 何を確かめたか

- 編集用のファイル集合だけで描画と TeX 出力を行う。未保存の章と文献を一つずつ変え、
  削除で失敗した後の復旧と古い応答の拒否を確認した。編集処理が原稿のファイルを保存しないことも検査した。
- 開いた数式の途中に閉じ括弧を欠く文字列を置き、ページが増えるまで伸ばしてから戻した。
  仮組版ではコンパイルと原稿実行の区間は 0 で、登録済みの `defer` が呼ばれる。
  正しい式に直した仮組版を、同じ式を新しい版で開いた描画命令と原稿位置に照合した。
  確定原稿の PDF は仮組版の前後で同じだった。
- 二枚とも 720 × 405 pt。図の左端を 420 pt から 350 pt に変えたとき、
  横の行の右端は約 420 pt から約 350 pt に移り、下の行の右端は両方とも約 688 pt。
  PDF の文字の位置とプレビューの位置を 0.1 pt 以内で照合した。
  `wrap=false` の二枚目では図を動かしても本文と数式の位置は変わらない。
  枠外への配置、入れ子、本文と枠の高さ超過、未知の拡張子でも既存の出力を保つ。
- PowerPoint ではパッケージ内のテキストとベクトル図形を調べた。
  さらに Windows の PowerPoint 本体で一時コピーを開いて二枚を PNG に書き出し、
  先頭のテキストを変更して別名保存し、再度開いて変更を読み取った。
  図中のラベルは編集できる。描画先の書体置換による差、数式エディター、リンクは互換性の対象外。
- beamer の TeX を独立したディレクトリで XeLaTeX に二回通し、二枚の題と出力を確認した。
  本文の字詰めと行末、別行数式の前後は PDF と異なる。
  個々の行の高さと幅を TeX が再計算するため、別行数式やリストはブロック開始位置の幅で近似している。

## デスクトップ側

fuzukue の別ブランチで Linux のヘッドレスクライアントを使用した。
`FUZUKUE_YUMARK_CANVAS` にビルドしたエンジンの絶対パスを設定する。
以下の `YULANG` はこのリポジトリのルートである。

```sh
FUZUKUE_HARNESS_LANG=ja FUZUKUE_SHOT_YUMARK_EDIT=1 FUZUKUE_SHOT_YUMARK_DRAFT=1 \
FUZUKUE_SHOT_YUMARK_ARTICLE="$YULANG/examples/yumark_article" \
FUZUKUE_SHOT_YUMARK_SLIDES="$YULANG/examples/yumark_slides/main.yu" \
bash scripts/shot.sh --fuzukue-client-editor target/slides
```

入力直後の段落の折り返し、固定した図の位置、未完成の式を保った `defer` の再計算、
取り消し、確定後の TeX を確認した。保存ダイアログの代わりに撮影先に保存したファイルを使った。
実機の IME と OS の保存ダイアログは未検証。図のドラッグは次節で追加検査した。
組版結果と編集の範囲はホストの検査であり、新しい核の定理は主張しない。

初回の fuzukue の関連テストは 19 件を通過した。Linux の撮影結果は 25 枚。
見本の一枚目に一文加えたとき、画面上の図の領域（左上 1304,246、右下 1514,404）では
元の画像に対して入力直後も組版完了後も画素の変化がなかった。左の本文には両時点で変化があった。
図と文字の重なりを分離できない場合や、固定した枠の内部を編集する場合は次の組版を待つ。

## 配置枠の移動と式の展開

上記のビルド後に次の検査を実行した。入力は作例またはテスト内の文字列。

```sh
python3 -B tools/census/yumark_place.py target/release/examples/yumark_canvas
python3 -B tools/census/yumark_slides.py target/release/yulang target/release/examples/yumark_canvas
python3 -B tools/census/yumark_editor.py target/release/examples/yumark_canvas
```

- 移動要求のコンパイルと原稿実行の計数はともに 0。ページに依存する `defer` を二枚に置き、
  再評価されることを確認した。移動中に確定済みの PDF と TeX は変化しなかった。
  同じ座標で確定したときに紙面が一致し、重ね描きの枠では本文の位置も変わらなかった。
- 古い版、用紙外の位置、計算式、別名、使い回した引用からの移動を拒否した。
  標準の呼び出しと同名の自作関数、子原稿、本文だけ変えたときの再利用を Rust 側でも検査した。
- 一枚目の曲線を (420, 90) から (360, 110) に移動したとき、PPTX 中の四つの文字ラベルが
  それぞれ左へ 60 pt、下へ 20 pt 移ることを XML で確認した。今回の差分では PowerPoint 実機を使っていない。
- fuzukue の独立ブランチ `work/yumark-desk` で関連テスト 21 件と上記の Linux 撮影を実行した。
  計 29 枚。図の移動、取り消し、やり直し、Esc による中止で原稿と画素を比較した。
  `x=400+20` の図は外側の `\place` 全体を開き、`400+2+20` に編集して組み直した。
  テキスト枠では応答を待たずにボタンを放し、最後の座標 (380, 110) を採用した。
  枠内の文字編集と枠の移動を一回ずつ取り消した。
- 上の移動後の原稿と、デスクトップから保存したテキスト枠の beamer 原稿をそれぞれ
  XeLaTeX で二回組み、各二枚の PDF を確認した。Windows 実機での入力や移動速度は未検証。

Yulang 側は整形、依存グラフ、ワークスペース、Wasm プレビューの検査と、対象を絞った
Rust テスト 156 件（ライブラリ 100、PPTX 4、章 50、セッション 2）が通過した。
