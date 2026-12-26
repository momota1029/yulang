# Yulang の型と計算

関数を二度呼ぶ。二択の答えを足す。進捗の点を一つ打つ。三冊とも、小さなプログラムを少し書き換えて、どこで型や実行結果が変わるかを追う。各ページの見出しの下に、そこで確かめることを一行で示した。

推論編では Koka との比較から型の制約を導く。計算編は代数的エフェクトやハンドラーの予備知識を前提としない。ライブラリーを使う側の問題から入りたいときは実例編が出発点になる。

| 入口 | PDF | Yumark 原稿 |
| --- | --- | --- |
| 型システムを比較する | [Yulang は何を推論するのか](yulang-inference-ja.pdf)（初版、表紙＋本文19ページ） | [改訂版の原稿](inference-ja.yu) |
| 計算の意味から考える | [計算を木として読む](yulang-effects-ja.pdf)（表紙＋本文10ページ） | [effects-ja.yu](effects-ja.yu) |
| プログラムから考える | [Yulang の型は何を守るのか](yulang-type-theory-ja.pdf)（表紙＋本文10ページ） | [ja.yu](ja.yu) |

## Yulang は何を推論するのか

同じ関数を二度使う `f (f x)` をライブラリー関数にくくり出したとき、
初期値が文字列でも結果が整数だと推論できるか。
Koka 3.2.9 と Yulang の両方で試し、必要十分な制約を求める。
[推論編の再現手順と根拠](inference.md)に各ページの作例と証明の範囲をまとめた。
初版 PDF の13ページでは `hit` だけ行が空だった。改訂版の原稿と[現行の作例](examples/siblings.yu)では、
`hit` と `miss` のどちらにも `[box]` が残る。外側のハンドラーの答えを変えると、実行時にどちらの要求が外まで届くか分かる。

| ページ | 内容 | 作例と証明 |
| --- | --- | --- |
| 1～7 | 二度の適用、合併型、構造的部分型、制約の消去 | [twice.yu](examples/twice.yu)、[twicecase.kk](examples/twicecase.kk)、[Twice.lean](Twice.lean) |
| 8～13 | 高階合成、操作の保護、書き込みと読み出しの型区間、親の行と操作の捕捉 | [routing.yu](examples/routing.yu)、[sharing.yu](examples/sharing.yu)、[siblings.yu](examples/siblings.yu) |
| 14～17 | 無限行の最小解、一つの閉路の所属判定、一般化と主性 | [partial.yu](examples/partial.yu)、[定理一覧](inference.md#lean-で検査する範囲) |
| 18～19 | 任意の反復回数に対する予測、初期値をそのまま返す分岐、比較の結論 | [skip.yu](examples/skip.yu)、[Twice.lean](Twice.lean) |

## 計算を木として読む

`x = bit()` と置いた後の `x + x` を `bit() + bit()` に書き換えてよいか。
関数と二分木から始めて、代数的エフェクトとハンドラーの考え方を導く。
Yulang での再開と捕捉の規則は後半で扱う。

| ページ | 内容 | 作例と証明 |
| --- | --- | --- |
| 1～3 | 値の共有と計算の繰り返し、葉に続きをつなぐ規則 | [coin.yu](examples/coin.yu)、[CoinTree.lean](CoinTree.lean) |
| 4～5 | 操作と継続、木の読み方が一意に決まる理由 | [CoinTree.lean](CoinTree.lean) |
| 6～7 | 全部集める場合と、最初の一度だけ答える場合 | [coin.yu](examples/coin.yu) |
| 8～9 | 同じ操作を使う関数を渡したとき、誰が答えるか | [nested.yu](examples/nested.yu) |
| 10 | 平らなリストから復元できない違い、検証の範囲 | [coin.yu の末尾](examples/coin.yu#L26-L33) |

## Yulang の型は何を守るのか

帳票の合計欄に`42`と印字する間に、呼び出し元が進捗を示す点を出す。
その点がCSVに混ざって`.42`になるのを、ライブラリーの利用者はどう防げるか。
出力を扱う権限が関数の型にどう現れるかを、Pythonでの解決法とYulangの実行例から追う。

| ページ | 内容 | 作例 |
| --- | --- | --- |
| 1～4 | 出力の捕捉、行の読み方、引数と戻り値の注釈 | [redirect.py](examples/redirect.py)、[report.yu](examples/report.yu) |
| 5～6 | 境界ごとの重み、部分型、合併型、ロール | [cell.yu](examples/cell.yu) |
| 7～8 | 継続を2回呼ぶ場合と、早期リターンで打ち切る場合 | [preview.yu](examples/preview.yu)、[return.yu](examples/return.yu) |
| 9～10 | 手法の選び方、先行研究、Leanの定理の範囲、プレビュー版の観測 | [limit.yu](examples/limit.yu) |

## 計算編と実例編の作例を試す

このディレクトリーで次のコマンドを実行する。
`yulang`は[リポジトリのビルド手順](../../README.ja.md)に従って用意する。

```sh
yulang check --types examples/coin.yu
yulang examples/coin.yu
yulang examples/nested.yu
yulang check --types examples/report.yu
yulang examples/report.yu
python3 check.py
```

[check.py](check.py)は標準ライブラリーだけで動く。
CLIの場所は環境変数`YULANG`でも指定できる。
ファイルを変更せず、注釈を変えた場合の型と出力、拒否される2例の診断も調べる。

照合対象は[Yulang 0.2.0-preview の `b0f1736ce2`](https://github.com/momota1029/yulang/tree/b0f1736ce215fb5b00562d8b2a70663fecbcc985)。
`report.yu`の出力は`. | total,42`で、`progress: () -> _`を`progress: () -> [out] _`に変えると点が縦棒の右に移る。

計算編の `nested.yu` では、`f: () -> int` に `[flip]` を足すと、外側で集めるリストが4件から1件になる。
`check.py` は両方の出力と推論型、末尾の二つの木の反例も照合する。

実例編の付録の `limit.yu` には、この版の処理系の挙動を記録した。
`check --types`は成功するが、実行すると`42`を出力した後に`invalid code image`で停止する。
[仕様§3.1](../../spec/03-expressions.md)に従い、末尾を1欄のレコード`{amount: 0,}`にした場合の出力は`420`。
検査スクリプトではこの2例を分けて報告する。

## Yumark で PDF を組む

三冊の原稿では `#` に続けて `: ` で副題を書き、`##` で話題を区切る。仕様や推論結果を引用するときは `> ` に続く `: ` に出典を置く。型の表示は `result` のコードフェンスに収め、作例のコードは実行するファイルから直接読み込む。

[一枚の組版見本](specimen.pdf)で、プログラム、推論型、数式、表の組み合わせを見られる。
[その原稿](specimen.yu)をひな形にできる。紙面の寸法、書体の切り替え、表紙の構成には
[標準テーマ](../../lib/std/mark/notes.yu)を使い、シリーズ固有の図版と作例の読み込みを
[layout.yu](layout.yu) に置いた。紙は B5 判、左右の余白は各 22 mm。
三冊とも表紙にページ番号を付けず、本文を 1 ページから数える。

| 用途 | 書体 | ファイル |
| --- | --- | --- |
| 日本語の本文、見出し | 原ノ味明朝 | `HaranoAjiMincho-Regular.otf` |
| コード、推論結果、識別子 | IBM Plex Mono Text | `IBMPlexMono-Text.otf` |
| 柱、ノンブル | IBM Plex Sans Medium | `IBMPlexSans-Medium.otf` |
| 数式 | Latin Modern Math | `latinmodern-math.otf` |

### 公開用の組版

組版には `std::mark::notes` を含む版の Yulang を使う。
推論型を照合した処理系の版は各編の実験記録に示した。上の書体を用意し、リポジトリのルートで実行する。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang
python3 papers/type-theory/press.py
```

[press.py](press.py) は Python 3 の標準ライブラリーで書体を探し、`YUMARK_BODY_FONTS` に原ノ味明朝、IBM Plex Mono、IBM Plex Sans の順でパスを指定して `yulang run` を実行する。
フォントはファイルごとに `YUMARK_FONTS`、`~/.yulang/share/yulang/fonts`、`kpsewhich` の順で探す。
四つのファイルをそろえたディレクトリーを `YUMARK_FONTS` に指定すれば TeX のインストールは不要。
レンダラーを別の場所にビルドした場合は、実行ファイルのパスを `YULANG` に指定する。
指定した原稿の組版がすべて成功した後で PDF を置き換える。
推論編では改訂版の原稿から組み直すため、初版 PDF を残したい場合は下記の `preview.pdf` への出力を使う。

```sh
cd papers/type-theory
python3 press.py specimen       # 組版見本だけ
python3 press.py inference      # 推論編だけ。ほかの二冊は effects と types
```

執筆中は [通常の CLI](../../README.ja.md#yumark-原稿を-pdf-に組む) でも
`yulang run inference-ja.yu -o preview.pdf` のように確認できる。
この経路では既定書体を使うため、コードの字幅や改行位置が掲載 PDF と異なる。

### 同じ体裁で書く

[短い入門原稿](../../examples/yumark_notes/quickstart.yu)では、`std::mark::format` と
`std::mark::notes` の読み込みに続けて `write_notes {} manuscript::get()` と書く。
`...` の後が本文である。`# 題名` の次の行に `: 副題`、引用の `> 本文` の次の行に
`: [出典](URL)` と書ける。[書き方と書体の設定](../../examples/yumark_notes/README.md)にまとめた。

| 紙面での役割 | 原稿での指定 |
| --- | --- |
| 番号と分野を手で指定する扉 | `\panel("01","制約の生成","入力と結果を分ける")` |
| 小見出し | `## 二つの下界`。番号を振らない小見出しには `\subhead("二つの下界")` |
| 本文中の識別子 | バッククォートで囲むか `\term("twice")` と書く |
| 入力と結果 | `yu` のコードフェンスは灰色の地、`result` のフェンスは青い縦罫 |
| 数式を含む比較表 | `\comparison` に列幅を渡す。各行は `\labels`、`\row`、`\final_row` で書き、行の間を一行空ける |
| ページ末の出典 | `\foot[出典]`。本文や出典のリンクには `[表示](URL)` を使う |

コード欄は空白と改行を保つ。英数字は一行 66 字を目安にし、長い式は意味の切れ目で折る。
三冊の作例は [examples/](examples/) から `example` と `excerpt` で必要な範囲を読み込む。
比較表は列幅の合計に一列当たり 8 pt の余白を加えて 392 pt にすると本文の幅にそろう。
見本の朱色の縦棒は、細い `i` と幅の広い `W` をそれぞれ四文字組んだ直後にある。

## 計算編の木と核の関係を検査する

[CoinTree.lean](CoinTree.lean) は [Yulang.Directed](../../lean/Yulang/Directed.lean) を取り込む。
`lean/` で次のコマンドを実行する。

```sh
lake build --wfail Yulang.Directed
lake env lean --trust=0 ../papers/type-theory/CoinTree.lean
```

| 定理 | 対象と結論 | 依存公理 |
| --- | --- | --- |
| `graft_assoc` | 任意の有限二分木への逐次合成の結合則 | `propext` |
| `fold_unique` | 葉と節の規則を満たす関数は、各木で畳み込みと一致する | `propext` |
| `embed_graft` | 木の埋め込みは核の `bind` と対応する | `Quot.sound` |
| `gather_shallow` | 保護つき要求も含む計算の収集は、継続を処理し直す浅いハンドラーで書ける | `propext`、`Quot.sound` |
| `gather_embed` | 埋め込んだ木の収集は、葉を左から列挙する畳み込みと一致する | `propext`、`Quot.sound` |
| `protected_result`、`allowed_result` | 8、9ページに対応する核の計算はそれぞれ掲載したリストを返す | `propext` |

核に埋め込む例の操作は一種類、境界は一つで、応答は真偽値。
`nested.yu` から核への変換は手で書いた。処理系で動かした作例の照合とは別に検査する。

## 実例編の付録の定理を検査する

[保証の範囲](../../lean/ASSURANCE.md)も参照。
以下はリポジトリの`lean/`で実行し、付録で取り上げた定理の型と依存公理を調べる。

```sh
lake build --wfail Yulang.Assured Yulang.DirectedHigherOrder
lake env lean --trust=0 --stdin <<'LEAN'
import Yulang.Assured
import Yulang.DirectedHigherOrder
#check Yulang.UnifiedInference.Certified.sound
#print axioms Yulang.UnifiedInference.Certified.sound
#check Yulang.DirectedHigherOrder.transport_opposite
#print axioms Yulang.DirectedHigherOrder.transport_opposite
LEAN
```

この版で`Certified.sound`が依存する公理は`propext`、`Classical.choice`、`Quot.sound`。
`transport_opposite`が依存する公理は`propext`と`Quot.sound`。
[リポジトリ全体の公理監査](../../lean/Audit.lean)は別に行う。
