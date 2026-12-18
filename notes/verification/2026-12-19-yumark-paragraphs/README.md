# 地の文の段落を追加して表示するまで

2026-12-19。Playground の和文論文（五ファイル、二ページ）を使い、
`0d20ede4dd` と `e2112147ad`（[段落の入力を分けた版](../../design/yumark-typesetting.md#地の文の段落を増減する編集試作2026-12-19)）を比較した。
親原稿の概要に三文字を挿入する操作と、末尾の章の後に空行を置いて「テスト」と書く操作を行い、
毎回元に戻した。[比較スクリプト](../../../web/playground/scripts/check-preview-paragraphs.mjs)
と[各回の結果](browser.json)を参照。

WSL2、Core i7-12700、Chromium 159.0.8154.58、1400 × 920、release Wasm、Wizer 使用。
同じブラウザで版ごとに独立したセッションを開き、一組予熱後に先後を交替して三組測った。
各欄は ms の中央値（最小〜最大）。表示は入力処理中から描画後二回目の
`requestAnimationFrame` まで。IME の変換中、初回読込み、入力後の色分けと PDF 出力は含まない。

| 操作 | 変更前 | 変更後 |
|---|---:|---:|
| 既存段落の編集から表示 | 40.2（36.6〜43.5） | 43.7（28.1〜51.6） |
| 段落追加時のコンパイル | 252.6（248.6〜255.4） | 0.6（0.6〜0.8） |
| 段落追加時の引数と VM | 8.3（7.7〜8.5） | 9.1（8.9〜9.1） |
| 段落追加時の組版 | 1.4（1.3〜1.5） | 1.3（1.2〜1.4） |
| 段落追加から表示 | 281.4（273.9〜281.9） | 30.5（27.3〜42.9） |
| 追加の取り消しから表示 | 277.4（275.5〜286.6） | 30.2（29.9〜48.4） |

段落追加から表示までの中央値は 89.2% 短縮した。追加時の VM は約 0.8 ms 増えた。
既存段落の編集から表示までの差はばらつきに埋もれた。入力の走査、実行、組版は各版で行う。
空の組にもリストとループの分岐が必要になる。事前コンパイルした Wasm は
32,203,907 から 32,601,490 バイトになった。各区間に別々のループを置いた試作は
34,841,252 バイトだった。変更前の調査、試作、両版の比較で合計三起動、計約 17 秒。
他のブラウザ、長い原稿、定義や構造の変更で再コンパイルする場合の速度は未確認。

## 再現

[書体と Wasm ツール](../../../web/playground/README.md#ビルドと検査)を準備してから、
リポジトリ直下で次を実行する。両版の起動時、各編集後と復元後にページの描画命令と
原稿位置を比較する。組版済みの段落数とは別に、コードの再利用も検査する。

```sh
tmp=$(mktemp -d)
git worktree add --detach "$tmp/base" 0d20ede4dd
(cd "$tmp/base" && npm ci --prefix web/playground && CARGO_TARGET_DIR="$tmp/out-base" npm --prefix web/playground run build)
npm ci --prefix web/playground
CARGO_TARGET_DIR="$tmp/out" npm --prefix web/playground run build
(cd web/playground && CHROMIUM="$(command -v chromium)" node scripts/check-preview-paragraphs.mjs "$tmp/base/web/playground/dist" dist)
```

## 正しさ

- 数式二つの後の地の文を新しい引数にしたため、`script_incremental` のその操作の
  再利用判定を成功に変更した。通常コンパイルと出力、数式リテラル、実行結果を照合する。
  三つ目の数式を加えると再コンパイルすることも検査した。
- `yumark_chapters` で先頭・途中・末尾の挿入、二度描く章の副作用と位置、
  一ブロックへの変更、地の文を描けない書式と診断を照合した。
  Playground で見出しの追加は再コンパイルし、地の文だけの追加はコードを再利用した。
  ブラウザの PDF は日英の見本と文献原稿についてネイティブ版とバイト単位で一致した。
- Lean の `Block.rebind_paragraphs` の公理は `propext`。確認したのは
  `Yulang.ManuscriptEdits` の範囲である。

```sh
cargo test --locked -p yu-core --features syntax,pdf --test script_incremental --test yumark_chapters -- --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --lib -- 'recursive::branch::vm::' 'syntax::script::document::' 'syntax::script::render::' 'syntax::script::manuscript::' 'syntax::script::effects::graph::' --test-threads=3
cargo test --locked -p yu-core --features syntax,pdf --test script_rows -- 'manuscript' 'math' --test-threads=3
export CHROMIUM="$(command -v chromium)"
sh web/playground/scripts/build-preview.sh --precompile
node web/playground/scripts/check-preview.mjs "file://$PWD/target/yumark-preview.html"
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
python3 -B tools/census/yumark_browser_pdf.py target/debug/examples/math_pdf target/yumark-preview.html
(cd lean && lake build --wfail Yulang.ManuscriptEdits &&
  { echo 'import Yulang.ManuscriptEdits'; grep '^#print axioms Yulang.ManuscriptEdits\.' Audit.lean; } > "$tmp/ProseAudit.lean" &&
  lake env lean --trust=0 "$tmp/ProseAudit.lean")
```
