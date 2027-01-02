# Yuami

Yuami は型推論と代数的エフェクトを備えた関数型スクリプト言語です。
一度の集計から、論文のグラフとその結果を説明する一文を作れます。
グラフを描くのと同じ[作図ライブラリ](lib/std/mark/drawing.yu)で、動画の一コマもゲームの画面も描けます。

**[紙面で日照時間を選ぶ](https://yulang.momota.pw/sunlight/ja/)** · [Yuami を試す](https://yulang.momota.pw/) · [Yumark を試す](https://yulang.momota.pw/yumark/) · [ガイド](https://yulang.momota.pw/ja/guide/) · [リファレンス](https://yulang.momota.pw/ja/reference/) · [インストール](#インストール) · [English](README.md)

## どちらの株が重い？

肥料 A と B で育てた架空の 8 株を比べます。4 株ずつの平均では、A のほうが 0.5 g 重いという結果です。
[紙面を開いて](https://yulang.momota.pw/sunlight/ja/)「1 時間以上」、次に「2 時間以上」を選んでみてください。

[<img src="examples/yumark_statistics/sunlight/plants-0.ja.png" width="411" alt="全 8 株では A が平均で 0.5 g 重い。">](https://yulang.momota.pw/sunlight/ja/)
[<img src="examples/yumark_statistics/sunlight/plants-2.ja.png" width="411" alt="日照 2 時間以上の 4 株では B が平均で 0.5 g 重い。">](https://yulang.momota.pw/sunlight/ja/)

日照が 1 時間以上の株では両群の平均が等しくなり、2 時間以上に絞ると逆転します。
棒グラフの上の一文も「A が 0.5 g 重い」から「B が 0.5 g 重い」に変わります。

Yumark は Yuami で文書を書くためのマークアップ記法です。
次の抜粋では、`summary` と `weights` が同じ集計結果 `data` を受け取り、それぞれ文章とグラフを作ります。

```yuami
\my data = sample cutoff;
\my label = cutoff.show;
日照 \label; 時間以上。\summary(data)。

\weights(plants, data)
```

同じ[原稿](examples/yumark_statistics/sunlight/main.yu)から、[印刷用の PDF](https://yulang.momota.pw/sunlight/ja/paper.pdf) も作れます。
ブラウザで開く HTML には、5 通りの条件であらかじめ組版した結果が入っています。

[集計とテスト](examples/yumark_statistics/sunlight/plants.yu) · [作図](examples/yumark_statistics/sunlight/chart.yu) · [出力手順](#ビルド)

## 6 万行の CSV から店舗別の売上を求める

[売上の集計例](notes/verification/register-throughput/groups/mixed/table.yu)で、CSV を開いてから 1,000 店舗分の件数、数量、売上を集計し、出力を整えるまでの時間を測りました。
[計測記録](notes/verification/register-throughput/groups/mixed/plain.md)では、予熱後 63 回の中央値が **4.91 ms** でした。起動とコンパイルの時間は含みません。

[統計ライブラリ](examples/stats/README.md)を使うと、[回帰直線と信頼帯](examples/yumark_statistics/main.yu)や[主成分分析の結果](examples/yumark_statistics/pcatools.yu)も紙面に描けます。

## 数列から作った動画と、音で遊ぶゲーム

[<img src="examples/yumark_movie/previews/paperbeat.jpg" width="420" alt="PAPER BEAT の動画。組版言語で、作曲。">](examples/yumark_movie/previews/paperbeat.mp4?raw=true)
[<img src="examples/window/chimes.png" width="360" alt="CHIMES のゲーム画面。球を落として五つのピンを光らせる。">](examples/window/README.md)

- [PAPER BEAT を見る（44 秒）](examples/yumark_movie/previews/paperbeat.mp4?raw=true)。4 秒目から、音が鳴るたびに黄色い丸が次の点へ移ります。
  [原稿](examples/yumark_movie/paperbeat.yu)の数を一つ変えると、点の高さと音の高さが一緒に変わります。
  [動画出力に必要なツールと音声のクレジット](examples/yumark_movie/README.md)
- [CHIMES を遊ぶ](examples/window/README.md)。球を落として五つのピンを光らせます。
  左のピンに当たると左から音が聞こえ、弱く当たると音も小さくなります。
  [ゲーム](examples/window/chimes.yu)の起動には `window` 機能を有効にしたデスクトップ版が必要です。

## クリックを待つコードで、左右の両方を試すには？

[この例](examples/window/replay.yu)では、`aim` が `click()` を呼ぶのは一度だけです。

```yuami
use std::window::*
use std::mark::drawing::*

my aim() =
    my p = click()
    if p.x < 320: "left" else: "right"

my try_both(body: [pointer] _) = catch body:
    pointer::read _, k -> [k (120,180), k (520,180)]
    result -> [result]

say: try_both: aim()
```

```text
[left, right]
```

窓は開きません。`catch` で定義したハンドラが入力の要求を受け取り、
クリックの後に続く計算 `k` を左の座標と右の座標で 1 回ずつ再開します。
入力を求めるエフェクト `pointer` は、`try_both` が受け取る計算の型にも現れます。

<details>
<summary>探索を組み立て、推論された型を読む</summary>

Yuami では、早期 return、ループ、可変な変数、例外、非決定的な探索までが、普通のエフェクトとして書かれています。
型は推論され、関数の型には、その関数が起こしうるエフェクトが現れます。

```yuami
{
    my a = each 1..15
    my b = each a..15
    my c = each b..15
    guard: a * a + b * b == c * c
    (a, b, c)
}.list.say
```

```text
[(3, 4, 5), (5, 12, 13), (6, 8, 10), (9, 12, 15)]
```

`each` は値を一つ選び、`guard:` は条件に合わない分岐を捨て、`.list` はすべての結果を集めます。

エフェクトは自分でも宣言できます。次の例では、ハンドラが継続 `k` を 2 回呼ぶので、一度の実行で 8 通りの道筋をすべてたどります。

```yuami
act flip:
    our coin: () -> bool

pub all_paths(action: [flip] _) = catch action:
    flip::coin(), k -> all_paths(k true) + all_paths(k false)
    v -> [v]

my paths = all_paths:
    my a = if flip::coin(): 1 else: 0
    my b = if flip::coin(): 10 else: 0
    my c = if flip::coin(): 100 else: 0
    a + b + c
say paths
```

```text
[111, 11, 101, 1, 110, 10, 100, 0]
```

`yuami check --types` で推論された型を見られます。`all_paths` は `flip` を起こしうる計算を受け取り、残りのエフェクト `'r` だけを残します。

```text
all_paths: 'a [flip, 'r] -> ['r] list 'a
```

</details>

なぜ同じ関数を二度呼ぶだけで、型推論の差が見えるのでしょうか。
[研究ノート三冊](papers/type-theory/)では、[Koka と比較する型推論](papers/type-theory/yulang-inference-ja.pdf)、
[計算の木から導くハンドラー](papers/type-theory/yulang-effects-ja.pdf)、
[進捗の点が CSV の金額を変える例](papers/type-theory/yulang-type-theory-ja.pdf)を、動かせる作例とともに解説します。

## Yumark で論文を書く

論文の本文も数式も、図を描くコードも一つの `.yu` ファイルに書けます。
下のバラ曲線は、`for` ループで `k` を 3、4、5 と変えながら描きました。花びらの数は、両端では `k` と同じですが、真ん中では 8 枚になります。

<img src="examples/yumark_graphics/roses.png" width="555" alt="式 r = cos(kθ) の下に、花びらが左から 3 枚、8 枚、5 枚のバラ曲線が並ぶ。">

[ブラウザ版の Yumark](https://yulang.momota.pw/yumark/) で「紙面編集」をオンにすると、組み上がった紙面に直接書き込めます。
仕上がったら「PDF」で書き出せます。

[プロジェクト一覧](https://yulang.momota.pw/yumark/projects/?lang=ja)では、複数の原稿をフォルダにまとめて管理できます。
原稿はこのブラウザに自動保存されます。別の端末で続きを書くには、「一括ダウンロード」で「原稿一式」を選び、
保存した ZIP を移動先の「取り込む」で開きます。

<details>
<summary>この花を自分で描いてみる</summary>

見本の `main.yu` の中身を次のコードに置き換えます。
`...` の後が原稿です。数式の下に `\roses;` と書くと、そこに図が入ります。

```yuami
use std::mark::format::*
use std::mark::article::*
use std::mark::drawing::*
use std::mark::plot::*

my teal = pen(width=70, fill=just:ink 211 244 238, ink 0 105 116)
my roses = drawing 36000 11000:
    for k in 3..5:
        my point_at t = polar(5000*cos_deg(k*t), t)
        scope translate(6000+12000*(k-3), 5500):
            paint teal: polyline: samples 360 0 360 point_at

write_article manuscript::get()

...

$$ r = cos(k theta) quad (k = 3, 4, 5) $$

\roses;
```

`samples 360 0 360` を `samples 24 0 360` に変えると、花びらが角ばります。

</details>

[一枚の研究ノート](examples/yumark_notes/) · [論文の見本](examples/yumark_article/main.yu) · [発表スライド](examples/yumark_slides/) · [数式を HTML に出力](examples/yumark_math.yu) · [その他の作例](examples/README.md#図形接続グラフを組版する) · [Yumark の仕様](spec/yumark.md)

## 現状

これは **Yuami 0.2.0-preview** で、型推論と実行系を作り直したものです。
この README の作例とコマンドは `main` のソースを対象にしています。配布版でまだ使えない機能があります。
構文や型の表示は今後変わることがあります。

- 言語仕様は [`spec/`](spec/) にあります。言語の意味はこれが正本で、Rust の実装はそれに従います。
- 型推論の核は Lean で形式化しています（[`lean/`](lean/)）。核の一部についての健全性定理は証明済みです。言語全体を一つの定理で覆う証明はまだありません。
- 前の実装（Yulang2）は tag [`yulang2-final`](https://github.com/momota1029/yuami/tree/yulang2-final) で終わっています。Yulang2 のリリースは `v0.1.0-alpha.*` です。

## インストール

```sh
curl -fsSL https://yulang.momota.pw/install.sh | sh
```

Windows では PowerShell で次を実行します。

```powershell
irm https://yulang.momota.pw/install.ps1 | iex
```

新規インストールでは `~/.yuami/bin` を `PATH` に追加します。すでに `~/.yulang` がある場合は、その中の `bin` を使います。
Yuami の旧名は Yulang です。`yuami` と `yulang` で同じコマンドを実行できます。
`.yu` ファイル、`yulang.lock`、エディターの設定はそのまま使えます。
ガイドでは Markdown のコードブロックに `yuami` と `yulang` のどちらを指定しても色分けされます。
旧版もインストーラーを通すと新しいコマンド名で起動できます。ヘルプやバージョンの表示は旧名のままです。
この版のインストーラーと実行ファイルは `YUAMI_` で始まる環境変数を読みます。
新名が未設定なら従来の `YULANG_` の設定を使います。旧版の実行ファイルには旧名で設定します。
0.2.0-preview.2 以降は [Zed](https://github.com/momota1029/yulang-zed) などで使える
[言語サーバー `yuami-lsp`](apps/yulang-lsp/README.md) も同時に入ります。
更新後にエディターを再起動してください。
ソースからビルドする[デバッグサーバー `yuami-dap`](apps/yulang-dap/README.md) では、行にブレークポイントを置いて変数の値を調べられます。
[VS Code](apps/vscode/README.md) では、拡張の実行環境に合う VSIX をリリースページから選びます。
Yumark の組版プレビュー、書体、PDF の書き出し機能が含まれます。
Linux（x86_64）、macOS（Intel と Apple Silicon）、Windows 向けのアーカイブは [releases](https://github.com/momota1029/yuami/releases) にあります。
削除は `scripts/uninstall.sh`（または `uninstall.ps1`）で行います。

## ビルド

コマンドラインのツールをソースからビルドするには、次を実行します。

```sh
cargo build --release --locked -p yu-core -p yumark-app --features yu-core/syntax,yu-core/pdf \
    --bin yuami --bin yumark-app --example math_pdf
./target/release/yuami run examples/window/replay.yu
```

クリックの例を実行すると、`[left, right]` と表示されます。

配布版と同じく、統計や組版でよく使う標準モジュールの検査済みの型情報を組み込むには、次のコマンドを Bash で実行します。
ビルド中に一度コンパイラを動かして型情報を生成するので、ビルド環境で実行できる対象に限ります。
読み込むモジュールと検査条件が合えば、CLI の初回起動から型情報を再利用できます。

```sh
bash scripts/release/build-checked.sh -p yumark-app --bin yumark-app --example math_pdf
```

[組版用の書体](#yumark-原稿を-pdf-に組む)を用意すると、冒頭の紙面も作れます。

```sh
src=examples/yumark_statistics/sunlight/main.yu
./target/release/yuami test "$src"
./target/release/yuami paper --strip-source "$src" sunlight.html \
    "0 時間以上" "1 時間以上" "2 時間以上" "3 時間以上" "4 時間以上"
./target/release/yuami -o sunlight.pdf "$src"
```

```text
yuami [run] [-o PATH] [--print-roots] FILE   プログラムを実行する
yuami repl [--depth N]                       対話モードを開く
yuami check [--types] FILE                   型検査し、pub な束縛の型を表示する
yuami test FILE                              ファイル内のテストを実行する
yuami movie [OPTIONS] FILE                   Yumark 原稿から動画を作る
yuami web [--standalone | [--external-js] [--precompute]] APP.yu [[-o] PAGE.html]
yuami paper [--external-js] [--strip-source] [--lazy-data] ARTICLE.yu [[-o] PAGE.html]
yuami paper [--external-js] [--strip-source] [--slider INITIAL] ARTICLE.yu [-o] PAGE.html CHOICE ...
yuami paper [--standalone | --external-js] [--strip-source] --input [LABEL=]NAME ... [--preset VALUES ...] ARTICLE.yu [[-o] PAGE.html]
```

`-` を渡すと標準入力から読み、`-e SOURCE` で一行のプログラムを実行します。

### 式を試す

[Playground](https://yulang.momota.pw/) の「REPL」タブでは、エディタの定義や `use` で
取り込んだ名前をそのまま使えます。例えばエディタに `my twice x = x + x` と書き、
REPL に `twice 21` と入力して Enter を押すと、`42` が返ります。
Shift+Enter で改行、↑ で履歴を呼び出せます。タブを切り替えても入力した定義は残ります。
エディタの編集、実行例の変更、REPL の停止やリセットでセッションが消えます。

端末で `yuami repl` か、引数なしの `yuami` を実行します。前の行で定義した関数を
次の行で呼び出せます。`:type` を付けると、式を実行せずに型を調べられます。

```text
yu> my twice x = x + x
yu> twice 21
42
yu> :type twice 21
int
yu> :quit
```

`{` でブロックを始めると、対応する `}` を入力した行で実行します。
途中に空行を入れてもかまいません。ブロック内で定義した名前はその中だけで使えます。

```text
yu> {
...     my x = 40
...     x + 2
... }
42
```

複数の定義をまとめて入力し、次の入力でも使うには、前後に `:{` と `:}` をそれぞれ一行で書きます。
`=` の後で改行して本体を字下げした定義は、空行で確定します。
`:cancel` で入力中のブロックを取り消し、`:reset` で最初からやり直せます。
コマンドの一覧は `:help` で表示します。

入力のたびに Playground と同じ環境で、それまでのコードを含めて実行し直します。
表示するのは新しい出力だけです。エラーがあれば、直前までのコードが残ります。
ファイル操作や通信、時計の読み取りには `yuami run` を使います。
引数なしの `yuami` にパイプで渡したプログラムは、従来どおり一つのスクリプトとして実行します。

### HTML で公開する

この版から作るアーカイブでは、`yuami` と同じ場所に `yumark-app` と `math_pdf` が入ります。
展開したディレクトリで、次のように同梱の見本を試せます。
組版用の書体が手元にない場合は、紙面を作る例にフォント同梱版を使います。

```sh
bin/yuami web --precompute share/yulang/examples/web/variance.yu -o sphere.html
bin/yuami web share/yulang/examples/web/latency.yu -o log.html
logs=share/yulang/examples/config-file-text
bin/yuami run "$logs/errors.yu" -- "$logs/events.txt"
bin/yuami run "$logs/report.yu" -- "$logs/access.txt" "$logs/events.txt" > report.html
YUAMI_BIN="$PWD/bin/yuami" bash "$logs/latency/build.sh"
bin/yuami paper --strip-source --slider "30 ms" share/yulang/examples/paper/threshold.yu \
    threshold.html "7 ms" "30 ms" "41 ms" "42 ms" "50 ms" "80 ms"
article=share/yulang/examples/paper
bin/yuami paper --strip-source "$article/projection.yu" -o projection.html
bin/yuami paper --strip-source --input "分子=p.txt" --input "分母=q.txt" --preset 2,2 --preset 2,1 "$article/circle.yu" circle.html
bin/yuami paper --strip-source --input "下限（ms）=limit.txt" --input "ログ=requests.txt" --preset 42 --preset 50 "$article/response.yu" response.html
```

`errors.yu` は `~"{stamp = ..}|{level = ..}|{message = ..}"` でファイルを 1 行ずつ読み、
種別が `ERROR` の 2 行と件数を端末に表示します。本文の `|` もそのまま残ります。
`report.yu` は 2 ファイルを集計し、最長の応答と最初のエラーを 1 ページの HTML にします。
エラーの本文が載るので、公開前に内容を確認します。

`latency/build.sh` は 2 つの見本ログから件数と合計時間だけを組版に渡し、
`index.html` と `index.pdf` の出力先を表示します。
HTML で下限を 41 ms から 42 ms に動かすと、全 20 件のうち該当する応答が 9 件から 6 件に減ります。

生成した HTML は JavaScript を切って最初の画面を読めます。
`threshold.html` では応答時間の下限を動かすと、組版済みの棒グラフと分数が切り替わります。
`projection.html` で本文の `(7,3)` を選ぶと、グラフ中央の段差が消えます。

`std::mark::inputs` で入力範囲を宣言した原稿では、組版済みの候補をすべて HTML に収めます。
このファイルを保存すれば、オフラインでも操作できます。`projection.html` では、受信中でも
初期値から 1 目盛り動かしたり、左右の端や本文の例を選んだりできます。
ほかの値を選ぶと、同じファイルの続きが届くまで待つことがあります。

必要になってから候補を転送する場合は `--lazy-data` を付け、
`yumark-choices-*.js` を HTML と同じ場所に置きます。最初に値を変えたときや、
`projection.html#d=7&k=3` のように初期値以外を指定したリンクを開いたときに追加の通信が発生します。
`--external-js` を付けた場合は `yumark-events-*.js` も同じ場所に置きます。

`circle.html` で分子の 1 と分母の 2 を入れ替えると、点が縦軸に関して対称な位置に移り、
横座標は 3/5 から −3/5 に変わります。更新後の分数も選択してコピーできます。
`response.html` のログに `GET /api/猫 took 68 ms` を 1 行加え、下限を 50 にすると、
割合は 2/4、合計は 140 ms です。ログ欄には UTF-8 のファイルをドロップすることもできます。

紙面の `--preset` で、数値欄の値を入力順にカンマで区切り、よく使う組を先に計算できます。
例えば下限を 42 にするだけなら、ログが元のままのときは HTML の中の結果を使います。
ログを編集したり別の値を入れたりすると、必要になった時点で Wasm を読み込みます。

自由入力のページは、隣にできる `yumark-*.js` と一緒に配るか、
`--standalone` を付けて 1 ファイルにまとめます。
`--strip-source` で除くのは原稿上の位置情報です。原稿のコメントや初期値も含め、
公開できるデータを使います。読者が書き換えた内容はブラウザ内で処理します。

配布先でインラインスクリプトを使えない場合は、`paper` や `web --precompute` に
`--external-js` を付け、HTML と同じ場所に生成された JS も置きます。
自由入力で `--external-js` を使う場合は HTTP(S) で配信し、同一オリジンの Worker で
WebAssembly を実行できる環境が必要です。`--standalone` とは併用できません。

ソースから組み立てるときは自由入力用に Rust の Wasm ターゲットが必要です。
リポジトリの[ビルドと公開の手順](apps/yumark-app/web/README.md)では、同じ書式のログを
コマンドラインでファイルから集計する例も紹介しています。

### 保存したプログラムを繰り返し実行する

`yuami run main.yu` は、モジュールを使うプログラムのうち、実行前に全体を検査して
レジスタ機械で実行できるものを対象に、検査済みの命令を保存します。
同じ版の言語サーバーでファイルを開いたときや保存したときにも、記録を作れます。
次の実行ではモジュールを再び探します。依存先を含むファイルの選択、本文、
ビルドのいずれかが変われば、通常の検査に戻ります。初期化と出力は毎回行います。

保存済みのソース本文は暗号化せずに記録します。未保存の編集は書き出しません。
記録の利用を止めるには、CLI とエディターを起動する前に環境変数
`YUAMI_CACHE=off` を設定します。通常のアンインストールでは記録を残します。
削除する場合はアンインストーラーに `--purge-cache`、PowerShell では `-PurgeCache` を
指定します。旧版のキャッシュも削除されます。現在の記録だけを消すには、
次のディレクトリを削除します。

- Linux では `$XDG_CACHE_HOME/yulang/checked`。未設定なら `~/.cache/yulang/checked`
- macOS では `~/Library/Caches/yulang/checked`
- Windows では `%LOCALAPPDATA%\yulang\checked`

保存できるのは最大 64 件で、認証用のデータを除いて 1 件 4 MiB までです。
保存先には利用者専用の領域を使います。Unix では、キャッシュの起点を利用者が所有し、
グループと他の利用者に書き込み権限がないことが条件です。その下の
`yulang` と `checked` は所有者だけがアクセスできるようにします。
記録を利用できない場合は通常の検査を行います。
原稿の組版、ファイルや時計などのホスト操作を含む命令、実行後にも検査を行う
プログラムは対象外です。`yuami check` と `yuami test` は毎回検査します。

### Yumark 原稿を PDF に組む

```sh
yuami examples/yumark_article/main.yu
yuami run examples/yumark_article/main.yu -o paper.pdf
```

`run` は省略できます。原稿が `write_article manuscript::get()` を実行すると、
最初の例は原稿の隣に `main.pdf` を、次の例は作業ディレクトリに `paper.pdf` を作ります。
`-o` は原稿に渡す出力先の候補です。通常のプログラムの標準出力や `--` 以降の引数は変わりません。

TeX を入れずに PDF やスライドを出力するには、[リリース](https://github.com/momota1029/yuami/releases)から
使用環境に合う `yuami-with-fonts`（旧版では `yulang-with-fonts`）を選びます。展開したフォルダの `bin` と `share` は
一緒に置いてください。VS Code のプレビューと同じ書体とライセンスが含まれています。
小さい CLI アーカイブやインストールスクリプトを使う場合、書体は別途用意します。
`latinmodern-math.otf`、`HaranoAjiMincho-Regular.otf`、
`HaranoAjiGothic-Medium.otf` のあるディレクトリを `YUMARK_FONTS` に指定できます。
未指定時は `bin/yuami` と同じインストール先の `share/yulang/fonts` を探し、
見つからない書体を `kpsewhich` で探します。[検証手順](notes/verification/yumark-latin-modern.md)も参照してください。

2 段組みの本文に全幅の図表を入れるには、[学術誌の作例](examples/yumark_journal/README.md)を参照してください。
[LaTeX の作例](examples/yumark_latex/main.yu)では、編集できる原稿を書き出します。

```sh
yuami examples/yumark_latex/main.yu -o paper.tex
pdflatex -no-shell-escape paper.tex
pdflatex -no-shell-escape paper.tex
```

生成された原稿の先頭行に使うエンジンが記されています。日本語の作例では XeLaTeX を使います。
[対応する要素と制限](examples/yumark_latex/README.md)も参照してください。

ビルド手順は [playground とガイド](web/docs/README.md)、[リファレンス](web/reference/README.ja.md) を参照してください。

## リポジトリの構成

| 場所 | 内容 |
|---|---|
| [`spec/`](spec/) | 言語仕様 |
| [`lean/`](lean/) | 型推論の核の Lean による形式化 |
| [`crates/yu-syntax`](crates/yu-syntax/)、[`crates/chasa-recover`](crates/chasa-recover/) | 構文解析 |
| [`crates/yu-core`](crates/yu-core/) | 型推論、VM、標準の prelude、`yuami` CLI |
| [`apps/yu-playground`](apps/yu-playground/) | playground 用の WebAssembly の入口 |
| [`web/`](web/) | サイト（playground、ガイド、リファレンス） |
| [`examples/`](examples/) | 例のプログラム |
| [`web/reference/`](web/reference/ja/reference/index.md) | 利用者向けリファレンスと宣言索引（英日） |
| [`syntax-reference/`](syntax-reference/) | 構文リファレンス（英日） |
| [`notes/`](notes/) | 設計文書と検証の記録 |

開発は `main` で行い、サイトも `main` から作られます。

## 名前の由来

Yuami（湯浴み）の名は、作者のテディベア「ゆきゆ」がお風呂好きなことに由来する。
前身の Yuki と Yulang も、ゆきゆにちなんで名づけられた。

## ライセンス

次のいずれかを選べます。

- Apache License, Version 2.0（[LICENSE-APACHE](LICENSE-APACHE)）
- MIT License（[LICENSE-MIT](LICENSE-MIT)）
