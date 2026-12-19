# 固定した描画先を要求する既定メソッド

Status: Draft（2026-12-19）

[role の仕様 6.1–4](../../spec/06-roles.md) と
[末尾原稿](../../spec/yumark.md) に基づく実装範囲。2026-12-19 に提案された
`manuscript::get().write_blog { … }` に既存のメソッド記法を使う。

```yulang
mod blog;

role WriteBlog 'm:
    where paper: Render('m, effects = 'e)
    our m.write_blog post = blog::write m post

impl WriteBlog 'm
```

## 選択と実行

一つの型変数を入力とする本体なしの `impl` が一つあり、role の公開メソッドが
それぞれ本体を持つ場合を扱う。`where` は role のメソッドに継承される。
上の例では `paper` を第1入力、メソッドの受け手を第2入力として `Render` を要求する。
`impl` 自体は無条件なので、実装の選択に再帰的な探索は増えない。
フィールド、固有メソッドとの優先順位は [既存のドット式](2026-12-18-role-at-use.md) に従う。
`blog::write` は既定本体の宣言元から解決する。

型推論では、受け手のポートを第2入力とする要求を本体の制約と同時に登録する。
出力の `'e` は新しい変数であり、辞書を要求するだけでは描画の効果を起こさない。
通常の第2入力には登録済みの実装が必要になる。`manuscript::get()` で受け取る
遅延原稿では、描画用の辞書を原稿から導く。`Format` の `block` を確認し、
実際に `render` を呼ぶ経路で原稿を描画する。

実装範囲はエントリで宣言する一引数の role と、引数を持たない構造体を
第1入力に固定した二引数の要求である。関連する行を指定するときは出現ごとに
新しい変数を使う。任意の条件付きの総称実装、署名だけのメソッドの総称実装、
出力行の明示的な共有、別ファイルからの role 自体の公開はこの経路の対象外である。

## 核との対応

[FixedReceiver.sound](../../lean/Yulang/FixedReceiver.lean) は、既定本体が選ばれた後に
固定した型構築子と受け手の変数を入力とする要求を加え、[BindingClauses](../../lean/Yulang/BindingClauses.lean)
の辞書スロット移動を用いる。有効な宣言、推論の成功、具体化と環境の対応を仮定し、
有限の実行接頭辞の安全性、宣言の接続、要求の和集合と追加要求の解決を示す。
ソースからの既定本体の選択、Rust の型推論との対応、描画用の辞書の導出は証明の範囲外である。

## 糸かけの見本

[main.yu](../../examples/yumark_blog/main.yu) の分割数を変えると、
`each 1..<n` で印を一つずつ選び、各印から四方向の線分を `each` で取り出す。
`nondet::list` が全体を `4(n-1)` 本の線分にまとめる。

[blog.yu](../../examples/yumark_blog/blog.yu) は記事情報を受け取り、見本の
`--metadata` では一つの JSON オブジェクトを出力する。著者とカテゴリは文字列の配列、
下書きフラグは真偽値である。通常の描画では `metadata::get()` にタイトルと署名を返す。
記事情報の取得時も原稿ファイルのトップレベルの式は実行される。
この出力形式は見本に閉じている。loam-ssg での読み込みは別途実装する。

```sh
cargo run -p yu-core --features syntax --bin yulang -- run examples/yumark_blog/main.yu -- --metadata
cargo run -p yu-core --features syntax,pdf --example math_pdf -- --html examples/yumark_blog/main.yu /tmp/yumark-blog.html
cargo test -p yu-core --features syntax --test script_rows inherited
cargo test -p yu-core --features syntax --test yumark_chapters blog_method
```
