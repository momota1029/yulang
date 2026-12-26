# Yumark の紙面とアプリを HTML で配る

[球面の次元と分散](paper/main.yu)は、次元を選ぶと本文中の分数が変わる。
[三角形の面積](paper/area.yu)では、底辺の分割数に合わせて階段の図、図の説明、面積の上下界が変わる。
[遅い応答は何割か](paper/threshold.yu)では、応答時間の下限に合わせてグラフと分数が変わる。
いずれも同じ原稿から通常の HTML と PDF を作れる。選択肢を渡す紙面は既定では単独で開ける HTML になる。
JavaScript を切っても初期値の紙面が読める。

| 原稿と目的 | ビルド | ブラウザで行う処理 |
| --- | --- | --- |
| 組版済みの紙面で図や式を動かす | `yulang paper` | 事前に組んだ部分を差し替える |
| 数値やログを編集して式と図を組み直す | `yulang paper --input` | 用意した例にない入力だけ Wasm で再計算する |
| ボタンで操作する小さなアプリ | `yulang web --precompute` | 事前に計算した画面に切り替える |
| 自由入力を処理するアプリ | `yulang web` | 最初の編集かクリックで Wasm を読み込む |

## 配布版で試す

この版の配布アーカイブを展開し、そのディレクトリで実行する。
`bin` の中の `yulang`、`yumark-app`、`math_pdf` は同じ場所に置く。
自由入力用の Wasm は `yumark-app` に含まれ、原稿の処理に Rust、Python、Node.js は要らない。
組版に必要な書体もまとめて用意するには `yulang-with-fonts` を使う。

```sh
examples=share/yulang/examples
bin/yulang web --precompute "$examples/web/variance.yu" -o sphere.html
bin/yulang web "$examples/web/latency.yu" -o log.html
bin/yulang web --standalone "$examples/web/book.yu" -o book.html
bin/yulang paper "$examples/paper/panel.yu" panel.html "n = 2" "n = 100"
```

出力先を省くと、入力と同じ場所に拡張子を `.html` に変えたファイルを作る。
出力先は `-o` を省いても指定できる。紙面に候補を渡すときは出力先を明記する。
`yulang web --help` と `yulang paper --help` で引数を確認できる。

### 同じログの書式をファイルから読む

[画面で集計する例](../examples/latency.yu)と
[ファイルから最長の応答時間を探す例](../../../examples/config-file-text/slowest.yu)は
どちらも `~"GET /api/:resource took :duration ms{ending = ..}"` を使う。
画面では入力した下限を変えて絞り込める。端末では `fold_lines` がファイルを
分割して読み、名前を指定した順に各ファイルの集計を表示する。

```sh
logs=share/yulang/examples/config-file-text
bin/yulang run "$logs/slowest.yu" -- "$logs/access.txt"
```

見本では 3 件、合計 120 ms、最長は `/api/orders` の 72 ms になる。

### 同じ集計を紙面で動かす

[ログ集計アプリ](../examples/latency.yu)の最初の 4 行を使って、
応答時間の下限だけを変える紙面を組む。次の例では、0 から 80 ミリ秒まで
1 ミリ秒刻みで、棒の色、割合を表す分数、合計時間をあらかじめ計算する。

```bash
bin/yulang paper --strip-source --slider "30 ms" share/yulang/examples/paper/threshold.yu \
    threshold.html {0..80}" ms"
```

POST の行を除いた 3 件のうち、41 ミリ秒以上は 2 件で合計 113 ミリ秒、
42 ミリ秒以上は 1 件で合計 72 ミリ秒になる。ブラウザでは、選んだ値に対応する
組版済みの差分に切り替える。`threshold.html` だけで配布でき、Wasm は使わない。

[四乗の平均](paper/fourth.yu)は、単位球面上の点の第 1 座標を分散が 1 になるように
伸ばしてから、標準正規分布との違いを調べる。下の例は次元 1 から 60 までの
曲線上の点と二つの分数を先に組む。次元 57 で、差が初めて 1/10 以下になる。

```bash
article=share/yulang/examples/paper
bin/yulang paper --strip-source --slider "n = 9" "$article/fourth.yu" fourth.html "n = "{1..60}
bin/yulang run "$article/fourth.yu" -o fourth.pdf
```

[フィボナッチ数の差](paper/cassini.yu)は、連続する 3 項を使った積の差を調べる。
35〜45 番目まで、Yulang の任意精度整数で計算した結果と、二進で有効 53 桁に
丸めた積を引いた結果を並べる。後者の計算も整数で行う。
ブラウザでの[検査](check/numbers.js)では、JavaScript の `BigInt` と
`Number` を使って独立に求めた値と照合する。

```bash
bin/yulang paper --strip-source --slider "n = 40" share/yulang/examples/paper/cassini.yu \
    cassini.html "n = "{35..45}
```

### 原稿で二つのスライダーを連動させる

[球面と立方体の影](paper/projection.yu)では、次元 `d` を 2 から 16 まで、項数 `k` を
1 から `d` まで動かせる。最初は `(d,k)=(10,4)`。次元を 3 に下げると項数も 3 になる。
本文中の `(7,3)` を選ぶと、図と式がその例に切り替わる。

```sh
article=share/yulang/examples/paper/projection.yu
bin/yulang paper --strip-source "$article" -o projection.html
bin/yulang run "$article" -o projection.pdf
```

原稿で [std::mark::inputs](../../../lib/std/mark/inputs.yu) を読み込む。
`slider` の引数は入力名、表示名、下限、上限、初期値の順。
`up_to` は上限を別の入力の現在値にする。どの値でも範囲が空にならないよう、
子の下限を親の下限以下にする。初期値と読者の操作はこの範囲内に収める。

```yu
use std::mark::inputs::*

my dimension = slider "d" "次元 d" 2 16 10
my terms = up_to "k" "項数 k" 1 dimension 4
my a4 = formula:
    my d = value dimension
    rational(3*d,d+2)
```

`rational` はこの原稿で定義した分数を返す関数。数式に `\a4;` を埋め込む。
図は `drawing` の中で、目盛りを一度描き、曲線と階段をそれぞれ `layer` で囲む。
各 `formula` と `layer` の評価中に `value` がどの入力を読んだかを、関数の呼び出しや
条件分岐の先まで追う。項数だけを読む階段は 16 通り、次元だけを読む曲線は 15 通り。
二つを同じ式で読む場合は、有効な 135 通りを調べ、結果が同じなら組版を共有する。

[タイルを並べる例](paper/rectangle.yu)では、横 1〜12 枚、縦 1〜6 枚を別々に指定する。
面積と周の長さは、どちらも二つの値を読む。`9×4` を `6×6` に変えたときは、
面積の式を残し、周の長さの式と図を差し替える。

```sh
bin/yulang paper --strip-source share/yulang/examples/paper/rectangle.yu -o rectangle.html
```

[応答時間の区間を選ぶ例](../../../examples/config-file-text/latency/README.md)では、
先に `fold_lines` と文字列パターンでログを集計しておく。原稿は 101 行の集計表を読み、
選んだ区間の件数と合計を求める。図の二つの点はそれぞれ片方の入力だけで位置が決まる。

球面の例では、本文に `\example("d=7&k=3")[$(7,3)$]` と書くと、指定した箇所がリンクになる。
入力名は英字で始まる半角英数字、`_`、`-` の列。リンクには全入力の有効な値を一つずつ指定する。
`projection.html#d=7&k=3` のように URL で値を共有できる。

HTML は初期値の組版を含む。値を変えると、[JavaScript](paper/bounded.js) が
変わった箇所だけを差し替える。
前回読んだ入力に変更がなければ、その部分の候補は探し直さない。
表示内容が同じでも、条件分岐の先で読む入力が変われば、その情報は更新する。
JavaScript や gzip の展開機能がないブラウザと PDF では初期値の紙面を読める。
この機能には同じ版の `math_pdf` を使う。コマンド行に候補を渡す場合、`--input` を使う場合、
`MATH_PDF` で別のレンダラーを指定する場合は、原稿内のスライダーは初期値に固定される。

入力は最大 32 個で、範囲の端点は符号付き 32 ビット整数。
一つの式や描画レイヤーにつき、読み取り経路の分岐数の積と組み合わせの総数に
それぞれ 65,536 の上限がある。組版前の各候補のデータを合わせて 64 MiB まで扱える。
範囲が大きい場合は、次の自由入力を利用できる。

### HTML 一つで配る

既定では、入力を変えても追加の通信は発生しない。
`projection.html` では、本文と図に続き、初期値から各入力を 1 目盛り動かした結果、
左右の端を選んだ結果、本文の `\example` で指定した結果が先に届く。例えば `d` を 10 から 11 に変えると、
HTML の受信中でも曲線と分数が切り替わる。保存したファイルもそのまま開ける。

[公開時の処理](../src/publish/paper/bounded/embedded.rs) は、組版済みの候補を
届く順に分け、一つの候補を一度だけ収める。球面の例では、続けて 2〜4 目盛り動かしたときの
候補も残りより先に届く。小さな原稿などでは一つにまとめる。
ブラウザは受信済みの小さなデータを空き時間に展開する。
まだ届いていない候補を選ぶと、[同じ HTML の後半](paper/embedded.js) を待つ。
図と式がそろうまでは直前の組を保ち、待つ間に入力が変われば最後の指定だけを反映する。

### 必要になってから候補を転送する

原稿内の `std::mark::inputs` で宣言した入力では、配布時に `--lazy-data` を選べる。
例えば次のコマンドは、本文と初期値の図・式を HTML に、操作用の JS と組版済みの候補を
それぞれ別のファイルに書き出す。組版と計算は公開時に終わっており、Wasm は使わない。

```sh
mkdir -p site
bin/yulang paper --strip-source --external-js --lazy-data \
    share/yulang/examples/paper/projection.yu -o site/projection.html
```

| 指定 | 通常の初回表示で読むファイル | 初期値から変えたときに追加で読むファイル |
| --- | --- | --- |
| なし | HTML 一つ | なし |
| `--external-js` | HTML と候補を含む `yumark-events-*.js` | なし |
| `--lazy-data` | 操作用 JS を含む HTML | `yumark-choices-*.js` |
| `--external-js --lazy-data` | HTML と共通の `yumark-events-*.js` | `yumark-choices-*.js` |

`site` の中のファイルは同じ階層に置く。フォルダーごと保存すれば、ファイルから直接開いても動く。
`--external-js --lazy-data` では、同じ版で作った複数の記事が操作用 JS を共有できる。
更新時には JS を先に置き、古い HTML が参照するファイルもしばらく残す。

最初に値を変えたときだけ追加の読み込みを待つ。`projection.html#d=7&k=3` のように
初期値と異なる組を指定した URL では、開いた時点で候補も読む。通常の脚注リンクや
初期値を指定した URL では読まない。読み込み中に何度も動かした場合は最後の指定だけを反映する。
取得に失敗した場合は直前の図と式を保ち、入力欄をその値に戻す。もう一度動かすか、
本文中の同じ例を選ぶと再試行する。

`--lazy-data` はコマンド行の候補、`--slider`、`--input`、`--preset`、`--standalone` とは
併用できない。変化する箇所がない紙面は HTML 一つになる。

### 読者が入力する紙面

[円上の有理点](paper/circle.yu)で、傾きの分子と分母を一つずつ指定する。
紙面を開いた時点で、傾き 1/2 に対する図と座標、等式 3² + 4² = 5² が読める。
2/1 にすると、横座標だけが 3/5 から −3/5 に変わる。2/3 では 5² + 12² = 13² になる。

```sh
article=share/yulang/examples/paper
bin/yulang paper --strip-source --input "分子=p.txt" --input "分母=q.txt" \
    --preset 2,2 --preset 2,1 --preset 2,3 --preset 1,3 --preset 1,1 "$article/circle.yu" circle.html
bin/yulang run "$article/circle.yu" -o circle.pdf
```

[ログに行を加える紙面](paper/response.yu)は下限とログの本文を受け取る。
下限を 50 にし、ログの末尾に `GET /api/猫 took 68 ms` を加える。
4 件中 2 件、合計 140 ミリ秒となり、棒が 1 本増える。
ログ欄には UTF-8 のテキストファイルをドロップできる。「ファイルを開く」でも選べる。
`~"GET /api/{name = ..} took :duration ms{ending = ..}"` で `v2/x-7` のような名前も区切りまで読む。
集計には読み取れた全件を使い、図には最初の 8 件まで描く。

```sh
article=share/yulang/examples/paper
bin/yulang paper --strip-source --input "下限（ms）=limit.txt" --input "アクセスログ=requests.txt" \
    --preset 42 --preset 50 "$article/response.yu" response.html
```

原稿は `resource::read "limit.txt"` のようにデータを読む。発行時に
`--input ラベル=ファイル名` を繰り返す。ラベルを省くとファイル名が表示される。
原稿と同じディレクトリにある通常ファイルを指定する。数字だけの短い初期値には
一行の欄を、それ以外には複数行の欄を使う。選択肢や `--slider` とは併用しない。

配布するのは HTML と、隣に生成される `yumark-code-*.js` と `yumark-paper-*.js`。
同じ版の紙面をまとめて置くとコードを共用できる。一枚で渡すには `--standalone` を加える。
**初期データ、原稿、コメントは公開物として扱う。** `--strip-source` は
原稿の位置情報を除く。実際のアクセスログを扱うときは公開できる見本で発行し、
読者のファイルはページを開いてから手元で選ぶ。

#### よく使う値を先に組む

`--preset` を一つ指定するごとに、数値欄の組を一つ追加する。数値欄は、初期ファイルが
ASCII の数字 1〜32 桁と任意の末尾改行（LF または CRLF）だけのもの。
数値欄を指定順にすべて書き、間をカンマで区切る。先頭の 0 も区別し、末尾の改行は
各ファイルに合わせて補う。初期値と重なる指定、重複、原稿が受け付けない値は発行時にエラーになる。

上の例で分子と分母を 2、1 にする操作や、元のログのまま下限を 42 にする操作には
Wasm が要らない。ログを編集した後に下限を 42 にしても、元のログで集計した答えは使えない。
数値欄以外は初期データと改行まで一致するときだけ、組版済みの結果を使う。

[計算の流れを追う紙面](paper/mechanism.yu)は、この違いを 6 場面に分けて説明する。
次のコマンドで説明そのものも 1 枚の HTML にできる。

```sh
bin/yulang paper --strip-source share/yulang/examples/paper/mechanism.yu mechanism.html \
    "読むだけ" "下限 42" "50 と一行" "再び 42" "下限 −1" "元に戻す"
```

#### 何をどこで計算するか

1. 発行時に [Rust の組版器](../../../crates/yu-core/examples/math_pdf/html/reader.rs)が
   通常の HTML と同じ組版処理で本文・図・数式を作る。使った字形と新しい数値を組むための
   字形を取り出す。発行側で Wasm も初期化し、最初の HTML がバイト単位で一致することを確かめる。
2. 読むだけのときは紙面が初めから HTML にある。式を描く SVG、選択用の文字列と
   読み上げ用の MathML がそろっている。既定の分割版では、実際に値が変わるまで
   計算用の二つのファイルを読み込まない。[事前計算した例](paper/preset.js)に一致すれば、
   そのまま手元の結果を使う。Worker の手元にある入力も変わらない。
3. それ以外では[入力処理](paper/input.js)が、前回 Worker に渡した値から
   書き換えた欄だけを [Worker](worker.js) に渡す。
   下限だけを変えたときにログ本文を送り直す必要はない。Worker 内の
   [Wasm](../../../crates/yu-core/examples/math_pdf/live.rs) は発行時の状態から再開する。
   Worker は圧縮された状態データを少しずつ展開し、Wasm のメモリに直接書き戻す。
   原稿を検査し直すことなく、新しいデータで原稿を実行し、変化した式を組む。
   読者のデータを送信する処理はない。
4. 計算結果の差分は常に最初の紙面を基準にする。JavaScript は現在表示している変更分と
   新しい差分を突き合わせ、必要な部分を入れ替える。入力欄と変更のない数式はそのまま残る。
   古い応答は破棄する。計算に失敗した場合は入力を残し、最後に正しく計算できた紙面を表示する。
   「初期値に戻す」は手元にある最初の紙面を使う。

原稿は標準ライブラリを使う単一のファイルにまとめる。通常のファイル入出力を使わず、
初回の実行ですべての入力を読む。原稿の段落構成と式や図の配置は固定する。
文中の式に接する和文の開き括弧、閉じ括弧や句読点は式と一緒に折り返すため、
これらの位置も固定する。
図の高さはデータに合わせて変えられる。発行時に収録していない数式の字形や
組版できない式が必要になれば、その変更を反映せずエラーを表示する。
紙面の選択肢があらかじめ分かっている場合は、上の `--slider` の例なら計算用の配布物が不要になる。

### 区切りのあるログから取り出す

[区切りのあるログ](../../../examples/config-file-text/errors.yu)は
`~"{stamp = ..}|{level = ..}|{message = ..}"` で最初の二つの `|` を探す。
`10:01|ERROR|東京|注文失敗` なら本文は `東京|注文失敗` になる。
`ERROR` を種別の欄だけで判定し、ファイルごとに該当行と件数を出力する。

```sh
logs=share/yulang/examples/config-file-text
bin/yulang run "$logs/errors.yu" -- "$logs/events.txt"
```

### 集計した結果を HTML にする

[レポートの原稿](../../../examples/config-file-text/report.yu)は二つのログを読み、
応答時間の合計と最大値、エラーの件数と最初の本文を 1 ページにまとめる。
集計はすべて発行時に済む。表示には JavaScript も Wasm も使わない。

```sh
logs=share/yulang/examples/config-file-text
bin/yulang run "$logs/report.yu" -- "$logs/access.txt" "$logs/events.txt" > report.html
```

この例では `fold_lines` で各ファイルを 1 回ずつ読む。
`std::mark::html` で文字列を単独のブロックとして扱うと、その内容は組み立て済みの HTML として
段落に入る。ログの本文には `recorded_line` を使い、`render_inline` が `<`、`>`、`&` を
エスケープしてから段落を作る。公開前にリクエスト名とエラーの本文が公開可能か確認する。

## 同じ原稿から紙面を作る

以下ではソースから組み立てるため、`yulang` が呼び出す `yumark-app` を直接使う。
リポジトリのルートで実行する。HTML の作成と組版は Rust で行う。
`math_pdf` は[組版用のフォント](../../../README.md#typeset-a-yumark-manuscript)を使う。
フォント同梱版を展開した場合は、その中の `share/yulang/fonts` を
`YUMARK_FONTS` に指定できる。この手順で Wasm は使わない。

```sh
app=apps/yumark-app
paper="$app/web/paper"
out=target/yumark-web
mkdir -p "$out"
cargo build --locked --release -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --example math_pdf --bin yumark-app

target/release/yumark-app paper "$paper/main.yu" "$out/article.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
target/release/yumark-app paper "$paper/panel.yu" "$out/panel.html" \
    "n = 2" "n = 10" "n = 100" "n = 1000"
target/release/yumark-app paper "$paper/area.yu" "$out/area.html" \
    "n = 2" "n = 4" "n = 8" "n = 16"

target/release/examples/math_pdf --flow "$paper/main.yu" "$out/article.pdf"
```

別の場所にビルドした場合は `MATH_PDF` に実行ファイルのパスを指定する。
[式だけの原稿](paper/panel.yu)は[記事](paper/main.yu)と[同じ式](paper/results.yu)を埋め込む。
既存のページには例えば次のように置ける。高さは原稿の内容とボタンの折り返しに合わせる。

```html
<iframe title="球面の次元と分散" src="panel.html"
        style="display:block;width:100%;height:24rem;border:0"></iframe>
```

### 選択肢を増やす

ボタン版は最初の候補を初期値にする。候補が多いときは `--slider` に初期値の文字列を渡す。
次の Bash の例は 2 から 160 までを順に並べ、最初に 24 を表示する。

```bash
target/release/yumark-app paper --slider "n = 24" "$paper/panel.yu" "$out/dimensions.html" "n = "{2..160}
```

スライダーの位置は候補の順番に対応する。数値の間を補間する処理はない。
変わる部分の HTML をまとめて gzip 圧縮し、最初の入力時にブラウザ内で展開する。
操作には `DecompressionStream("gzip")` を使う。印刷時には選択中の紙面だけが残る。
ボタン版の候補は HTML の `template` に入る。候補を渡さないと操作用のスクリプトは入らない。

### 原稿から値を受け取る

- ビルダーは候補ごとに空の作業ディレクトリを用意する。候補を改行なしの UTF-8 で
  `yumark-choice.txt` に書く。複数の候補を同梱の組版器で作るときは、
  [発行処理](../src/publish/paper/render.rs)から `math_pdf --html-series` を 1 回起動する。
  [組版セッション](../../../crates/yu-core/examples/math_pdf/session.rs)が原稿を読み直し、
  検査済みのコードを再利用できる場合も、計算と組版はそれぞれのディレクトリでやり直す。
  候補が一つ以下の場合や、`MATH_PDF` で別の組版器を指定した場合は、従来の
  `math_pdf --html` を 1 回ずつ実行する。
  [値を読むコード](paper/values.yu)は `~"n = :digits"` と `to_int` で正の整数を取り出す。
  ファイルがない通常の組版では見本の初期値を 2 とする。
  このファイルの扱いは見本とビルダーの取り決めである。
- 入力に応じて、数式、同じ寸法のインライン SVG 図、単純な文字列の内容を変えられる。
  段落構造、式の数、原稿中の位置や外側の書式は固定する。
  変化する箇所の直前のブロックに一組の操作欄を置く。
  外部画像を参照する原稿では画像も同じ相対位置に配る。
- [出力処理](../src/publish/paper.rs)は `math_pdf` 固有の HTML を読む。
  同じ輪郭の字形を共有し、配置、基線、和欧文の間隔と読み上げ用 MathML を残す。
  SVG に最初から字形を置き、同じ式に透明な選択用テキストを重ねる。分数は `1/(n+1)` のように横一列でコピーできる。
  数式の SVG、選択用テキスト、MathML は一緒に交換する。`--strip-source` は生成物から原稿位置の属性を取り除く。
  書体が足りず有効な式を SVG にできない場合や、
  候補間で文書の構造が変わった場合は、出力を更新せずエラーにする。
- 信頼できる公開用の原稿を使う。`math_pdf` はビルド環境で各候補の原稿を実行する。
  作業ディレクトリの分離は権限の制限を意味しない。候補が増えると組版回数とビルド時の
  メモリ使用量も増える。配布した候補はすべて読者から参照できる。

## ボタンで操作するアプリ

[アプリの画面](../README.md)の定義と操作は一つの `.yu` ファイルに書く。
[球面の例](../examples/variance.yu)では、［n = 100］を押すと拡大後の分散が `100/101` になる。
この例にはフォントや Wasm 向けのツールは不要である。

```sh
app=apps/yumark-app
out=target/yumark-web
mkdir -p "$out"
cargo build --release --locked -p yumark-app --bin yumark-app
target/release/yumark-app web --precompute "$app/examples/variance.yu" "$out/variance.html"
```

`--precompute` は初期状態から到達できる全画面で、すべてのボタンを通常のクリックと同じ経路で検査する。
戻り先を決めるときは、見た目が同じでも内部状態が違えば別のページとして扱う。
結果は `cargo run --locked -p yumark-app -- precompute "$app/examples/variance.yu"` でも調べられる。
配列の先頭が初期ページで、各ページの `next` はボタン ID を 0 始まりのページ番号に対応させる。

この出力方式では、編集可能な入力欄、実行に失敗するボタン、64 ページまたは合計 512 遷移を超える展開を検出すると、
途中までの表を配らずビルドを中止する。表はプロセス内で直接 HTML に変換する。
これらの制限は小さな例を事前計算するために設けたもので、Yulang の言語規則には含まれない。

## 自由入力を受けて再計算する

[ログ集計](../examples/latency.yu)は `~"…"` で GET の行を読み取り、指定した下限以上の時間を合計する。
[本](../examples/book.yu)では原稿を入力して章を追加できる。どちらも入力が決まってから計算する。
最初のクリックか編集時にだけ、ブラウザが計算用のファイルを読み込む。Inbox の切り替えには不要である。

ソースから使う場合、次の手順で配布版と同様にアプリ用と紙面用の Wasm を一度だけ組み込む。
個々のアプリや紙面について、初期状態を公開時に計算する。

```sh
rustup target add wasm32-unknown-unknown
RUSTFLAGS="--remap-path-prefix=$HOME=/home --remap-path-prefix=$PWD=/yulang" cargo yumark-web >/dev/null
RUSTFLAGS="--remap-path-prefix=$HOME=/home --remap-path-prefix=$PWD=/yulang" cargo yumark-paper >/dev/null
target_dir="$(cd "${CARGO_TARGET_DIR:-target}" && pwd)"
export YUMARK_WEB_RUNTIME="$target_dir/wasm32-unknown-unknown/yumark-web/examples/yumark_web.wasm"
export YUMARK_PAPER_RUNTIME="$target_dir/wasm32-unknown-unknown/yumark-web/examples/yumark_paper.wasm"
cargo build --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yulang --bin yumark-app --example math_pdf
```

開発中は `YUMARK_WEB_RUNTIME` と `YUMARK_PAPER_RUNTIME` を設定せずに `yumark-app` をビルドしてもよい。
この場合は、自由入力を使う HTML を作るたびにビルダーが `cargo yumark-web` または `cargo yumark-paper` で更新を調べる。
配布用に組み込む場合は、ホストと同じ版から作った Wasm を指定する。ビルド時に一度圧縮し、
アプリを公開する時にはこの圧縮済みのバイト列を使い回す。
`CARGO_TARGET_DIR` を設定している場合は、以下の `target/release` を対応する出力先に読み替える。

```sh
app=apps/yumark-app
out=target/yumark-web
mkdir -p "$out"
target/release/yumark-app web "$app/examples/latency.yu" "$out/latency.html"
target/release/yumark-app web "$app/examples/book.yu" "$out/book.html"
target/release/yumark-app web --standalone "$app/examples/studio.yu" "$out/studio.html"
```

| 出力方式 | 配布するもの | ブラウザでの計算 |
| --- | --- | --- |
| `--precompute` | HTML 1 枚 | 事前計算した画面を切り替える |
| オプションなし | HTML と隣の `yumark-code-*.js`、`yumark-app-*.js` | 最初の操作で 2 ファイルを取得し、Worker 内の Wasm で実行する |
| `--standalone` | Wasm も含む HTML 1 枚 | 最初の操作で Worker を起動する。ファイル全体は最初から転送する |
| `--external-js --precompute` | HTML と操作用 JS | HTML 内の画面を切り替える |
| `--external-js` | HTML と操作用、共通コード、初期状態、Worker の JS 計 4 本 | 操作用 JS を先に読み、初回の操作で計算用の 3 本を読む |

オプションなしで公開するときは、出力先のディレクトリをまとめて静的サーバーに置く。
計算用のファイル名は内容で決まる。同じビルドの実行コードを同じ場所に置けば、ブラウザの HTTP キャッシュを再利用できる。
先に計算用のファイルを置き、次に HTML を更新する。古い HTML を開いている人が後で操作する場合には、
その版のファイルも必要になる。ビルダーは古い出力を削除しない。

## インラインスクリプトを使わずに公開する

配布先の Content Security Policy（CSP）が HTML 内の JavaScript を許可しない場合は、
`--external-js` を指定する。新しいディレクトリに生成し、HTML と同じ場所に JS も置く。

```sh
examples=share/yulang/examples
mkdir -p site
bin/yulang paper --external-js --strip-source --slider "41 ms" \
    "$examples/paper/threshold.yu" site/index.html "30 ms" "41 ms" "42 ms" "80 ms"
bin/yulang web --external-js --precompute "$examples/web/variance.yu" site/variance.html
```

この二つは Wasm も Worker も使わない。最初の画面は HTML に残し、
`yumark-events-*.js` が読めたときに操作を有効にする。選択肢も入力欄もない紙面では JS を出力しない。
組版とレイアウトにはインラインのスタイルを使う。サイトの CSP が同一オリジンのスクリプトと
そのスタイルを許可することを確認する。

自由入力の `web --external-js` と `paper --input … --external-js` は
HTTP または HTTPS で配信する。ファイル名が `yumark-worker-*.js` の Worker を同じ場所から読み込む。
ページの CSP では同一オリジンの Worker を、Worker の応答に付ける CSP では
WebAssembly のコンパイルを許可する必要がある。例えば
[検査用のサーバー](check/server.rs)は Worker の応答に限り
`default-src 'none'; script-src 'wasm-unsafe-eval'` を使う。
[Worker 自身に適用される CSP](https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Content-Security-Policy#csp_in_workers)
と [WebAssembly の制御](https://developer.mozilla.org/en-US/docs/Web/HTTP/Reference/Headers/Content-Security-Policy/script-src#unsafe_webassembly_execution)
も参照。ホストの設定はビルダーから変更しない。

ローカルのファイルから自由入力を使う場合は標準の分割出力か `--standalone` を使う。
`--standalone` と `--external-js` は併用できない。

## 動作と制約

- `yumark-app web` が扱うのは `yumark-app` の画面と操作を定義した単一ファイルである。
  原稿に `show_app` と `my tools()` を書く。通常の CLI スクリプトや組版用の原稿はそれぞれの出力先を使う。
- 信頼できる公開用のソースから作る。ビルダーは初期実行後の線形メモリのうち、変わった部分を保存する。
  コメント、初期状態、埋め込んだデータを含め、ソース全体が配布先から読めるものとして扱う。
  事前計算したページも、まだ表示していない結果を含む。
- [ビルダー](../src/publish/wasm/snapshot.rs)はネイティブと Wasm の両方で型検査と初期実行を済ませる。
  画面と版がバイト単位で一致し、Wasm のスタックが元の位置に戻った場合に HTML を出力する。
  作業用のスタックは配布対象から外し、初期化中に解放する一時領域は圧縮前にゼロで埋める。
  最初の操作時に [Worker](worker.js) が共通モジュールのメモリを必要なページ数まで広げ、
  アプリごとに保存した部分を書き戻す。操作ごとに同じ検査済みプログラムを実行し、
  前後の画面の差分だけを DOM に反映する。アプリの内部計算には毎回実行する部分がある。
  入力は変換の確定を待ち、最後の入力から 100 ミリ秒後に送る。操作に失敗すると確定済みの画面を保つ。
- 入力はブラウザ内で処理し、再読み込みすると初期状態に戻る。アプリは `Host::Preview` で動き、
  ファイル、時計、ネットワークには直接アクセスできない。公開用サーバーは静的ファイルを配信する。
- JavaScript を無効にしても最初の画面を読める。Wasm 版の操作には Web Worker、
  WebAssembly、`DecompressionStream("gzip")` などを使う。スクリプト、Wasm、`blob:` Worker を
  制限するサイトでは、配布先の設定との適合を確認する。

## ブラウザで検査する

検査は一時ディレクトリに試料を生成し、Chromium の DevTools Protocol 経由で操作する。
紙面には上の `math_pdf` と組版用フォント、アプリには組み込み用の Wasm かそのビルド環境が必要である。

```sh
export CHROMIUM=/path/to/chromium
cargo test --locked --release -p yumark-app --test yumark_web -- --ignored --test-threads=1
```

[紙面の検査](check/paper.rs)は各候補で通常の HTML を生成し、操作欄だけを隠して
画面全体の画像を比較する。図や分数の値、JavaScript 無効時、印刷用の表示も検査する。
[候補の遅延読み込みの検査](check/lazy.rs)は、配信を一時停止したままの連続操作、
記事間での操作用 JS の共有、取得失敗後に同じ例を選び直したときの表示を検査する。
[入力欄のある紙面の検査](check/input.rs)では、手入力とファイルの読み込み、IME、
取得失敗後の再試行を検査し、編集後の紙面を通常組版と画像で照合する。
[アプリの検査](check.rs)は JavaScript 無効時の初期表示、オフラインでの操作、IME の確定、
入力エラーからの復帰を調べる。さらに一時的なループバック接続で遅延読込、入力の競合、
共通ファイルの再利用、取得失敗時の再試行を検査する。
[外部スクリプトの検査](check/external.rs)では、ページでインラインスクリプトと
`blob:` Worker を許可せずに、紙面と両方式のアプリを操作する。
