# 定理と証明の標準モジュールの検査

2026-12-18。基準は `9f97632bb9`。[設計と核の範囲](../design/yumark-typesetting.md#定理と証明の標準モジュール)、
[一ページの原稿](../../examples/yumark_theorem/main.yu)、
[複数章の原稿](../../examples/yumark_article/method.yu)。

## 結果

- `article` 経由で「定義1」「補題2」「定理3」の順に組み、前方参照を含む四つのリンクと
  二組の「証明」「□」を確認した。`typeset` からの直接利用では章・節でのリセットと、
  別行の式だけを持つ証明を検査した。手元の同名宣言を優先し、両モジュールを使わない
  通常のスクリプトでは `lemma_ref` が未定義となる。
- 種類違い、重複、未登録の参照名について診断と直前の正常な HTML の保持を検査した。
  移行前から書ける無記名の定理、式から始まる定理、式の独立採番、前方参照と章節を
  組み合わせた小原稿では旧版と PDF、HTML、原稿位置の JSON がそれぞれバイト単位で一致した。
- 二ページの論文の PDF は移行前後とも 76,559 バイトで `cmp` が一致した。
  HTML の原稿範囲と内部 ID は変わるため、表示内容と参照先を照合した。
  二つの呼び出しだった見出しと末尾の印が、一つの文書引数を挟む形になった。
  外側の `\proof` の範囲は従来の両端 5 件に本文・式の 163 件を加えた 168 件を覆う。
  内側の原稿位置は残るため、位置の総数は 1,468 から 1,631、長い原稿では
  138,268 から 138,431 になる。重なる箇所をクリックして「空」一文字が選ばれることも確認した。
- Chromium 159.0.8154.58 をオフラインで使用した。証明内の式の編集でコードを再利用し、
  事前コンパイルの有無で初回・下書き・モジュール変更・型エラーと復帰を比較した。
  97 ページの原稿では差分と一括の紙面と位置が一致した。スクロール、短縮、古い応答の無視、
  下書きの復元、ファイルの往復と保存失敗も検査した。一ページの原稿を読み込んだ場合は
  入口名を `main.yu` にそろえてネイティブ版の位置 347 件と一致した。
  単一 HTML は事前コンパイルありで 21,859,651 バイト、なしで 17,523,523 バイト。

## 再現

リポジトリ直下で実行する。ネイティブの検算では Python の pypdf、MuPDF、
TeX Live の書体を使用する。[Wasm のビルド環境](../../web/playground/README.md)も参照。

```sh
cargo fmt --all --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --test script_incremental \
  --test script_modules --test yumark_chapters -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --lib -- 'syntax::script::document::' --test-threads=2
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
bin="$t/debug/examples/math_pdf"
python3 -B tools/census/yumark_article_chapters.py "$bin"
out="$t/yumark-theorem"
mkdir -p "$out"
src=examples/yumark_theorem/main.yu
symbols=$(sed -n 's/^const symbols = "\(.*\)";/\1/p' web/playground/preview/worker.js)
"$bin" --html "$src" "$out/theorem.html"
"$bin" --map --flow "$src" "$out/theorem.pdf" "$symbols" \
  "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)" \
  --body "$(kpsewhich HaranoAjiGothic-Medium.otf)" > "$out/theorem.json"
```

Rust は対象の統合テスト 82 件と単体テスト 7 件が成功した。計測用の 1 件は既定で除外。
Python の `check_statements` は他の二検査と分けて実行した。上のコマンドで三つをまとめて実行できる。
全テスト、Lean の再検証、速度比較は今回の対象外。

```sh
export CHROMIUM="$(command -v chromium)"
s=web/playground/scripts
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
npm ci --prefix web/playground
sh "$s/build-preview.sh" --no-precompile
cp "$t/yumark-preview.html" "$t/unprepared.html"
sh "$s/build-preview.sh" --precompile
html="$t/yumark-preview.html"
node "$s/check-preview.mjs" "file://$html"
node "$s/check-preview-archive.mjs" "$html" "$t/yumark-preview.png"
node "$s/check-long-preview.mjs" "$html"
node "$s/check-preview-start.mjs" "$html" "$t/unprepared.html"
```

一ページの作例を試すには、次の原稿ファイルを作り、上の単一 HTML で「開く」を選ぶ。
この版のプレビューはファイル名を五つに固定しているため、未使用の四つは空にする。
作業中の下書きは切り替える前に「保存」で別のファイルに書き出せる。

```sh
python3 - <<'PY' > "$out/theorem.yumark.json"
import json
from pathlib import Path
files = {p.name: "" for p in Path("examples/yumark_article").glob("*.yu")}
files["main.yu"] = Path("examples/yumark_theorem/main.yu").read_text()
print(json.dumps(dict(format="yumark", version=1, active="main.yu", files=files), ensure_ascii=False))
PY
```
