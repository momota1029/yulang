# 組版時に再計算する行内の文字列

2026-12-18。[設計と核の範囲](../design/yumark-typesetting.md#組版中に再計算する行内の箱試作2026-12-18)、
[一ページの原稿](../../examples/yumark_defer/main.yu)。ローカルの基準は 7bc9ab7512。
origin/main の 88a7583085 に先行変更を載せた作業用の版でも検査した。

## 原稿で試す

プレビューの親原稿を見本で置き換える。他のタブのファイルは使わない。
次の式は箱を含む行のページ番号と総ページ数を示す。HTML には「印刷版」と出る。

~~~yulang
\defer(sample="8",html="印刷版",\() -> (layout::here()).show + "/" + (layout::pages()).show)
~~~

## 結果

- Rust で組版の単体検査 13 件、math_pdf の単体検査 12 件、章の統合検査 20 件と
  差分の統合検査 13 件が成功した。計測用の 1 件は既定で除外した。通常の出力は一度だけで、
  保存した入力から異なる問い合わせに分岐した後も元の値を再現できた。式から say と
  args::get を使う試みはコンパイル時に拒否された。HTML では参照先が未登録でも代替表示が出た。
- [ネイティブの検査](../../tools/census/yumark_deferred.py)では前方の参照が
  「補題1（1ページ）」になった。10 pt と 19 pt の「甲」はそれぞれ 10000 と 19000 を返した。
  空の見本と空の結果、上下の実寸による改ページ、99 から始まる論理ページと総ページ数、
  伸長と縮小、未登録の参照先、複数行の拒否を検査した。
- 二行、八字の版面を使った。短い箱で一枚に収まるときだけ長い文字列を返すと
  1 → 2 → 1 の周期になる。四段落の別例では 2 → 4 → 3 → 2 となり周期 3 を報告した。
  二つ目の箱の影響で一つ目の結果が落ち着く例も通った。エラー時は正常な PDF を保持し、
  修正後は一括実行と PDF のバイト列、原稿位置が一致した。別途、既存の目次の 99 から
  100 への拡大と巻き戻し、明示幅の不足、章・式・証明とリンクも検査した。
- Chromium 159.0.8154.58 で単一 HTML をオフラインで開いた。文字幅を問い合わせる式の変更と
  復帰で紙面の描画命令と原稿位置を一括実行と照合した。周期 2 の診断には双方の応答と
  文字列が現れ、表示中の canvas は変わらなかった。既存の 97 ページ、138431 件の位置の
  例、古い応答の無視、下書き、読み込み、保存失敗も検査した。
- Lean の通常ビルドと監査に成功した。Yulang.DeferredLayout.replay の公理は propext、
  oscillation は propext と Quot.sound。前提と対象は設計メモのとおりである。
  全 Rust テスト、性能の比較、任意の Yulang 計算の停止性と Rust 実装の形式検証は対象外。

## 再現手順

リポジトリ直下で実行する。pypdf、MuPDF、TeX Live の書体と
[プレビューのビルド環境](../../web/playground/README.md)を使う。

~~~sh
cargo fmt --all --check
cargo xtask check-graph
cargo check --workspace --locked
cargo test --locked -p yu-core --features syntax,pdf --lib -- typeset::pdf::mixed --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --test yumark_chapters --test script_incremental -- --test-threads=2
cargo test --locked -p yu-core --features syntax,pdf --example math_pdf -- --test-threads=2
cargo build --locked -p yu-core --features syntax,pdf --example math_pdf --bin yulang
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
bin="$t/debug/examples/math_pdf"
python3 -B tools/census/yumark_deferred.py "$bin"
python3 -B tools/census/yumark_article_chapters.py "$bin"
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
~~~

~~~sh
export CHROMIUM="$(command -v chromium)"
npm ci --prefix web/playground
s=web/playground/scripts
sh "$s/build-preview.sh" --precompile
t=$(realpath -m "${CARGO_TARGET_DIR:-target}")
node "$s/check-deferred-preview.mjs" "$t/yumark-preview.html"
node "$s/check-preview.mjs" "file://$t/yumark-preview.html"
node "$s/check-long-preview.mjs" "$t/yumark-preview.html"
node "$s/check-preview-archive.mjs" "$t/yumark-preview.html" "$t/preview.png"
~~~
