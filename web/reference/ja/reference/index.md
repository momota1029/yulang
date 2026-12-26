# Yulangリファレンス

Yulang 0.2.0-previewの書き方と標準ライブラリを、目的、記号、関数名から調べられる。
検索語を空白で区切ると、`map リスト`のように複数の語を組み合わせられる。

<ReferenceLookup />

## 作りたいものから探す

[作品集](./gallery.md)から完成例を見て、作り方を一つずつ試せる。

| 作りたいもの | 最初に試すこと | 必要な環境 |
| --- | --- | --- |
| [文書・スライド](./documents.md) | [自転車旅の距離を集計し、図入りのPDFにする](./first-document.md) | [ブラウザ版Yumark](https://yulang.momota.pw/yumark/)で原稿を試せる。手元での組版にはフォントが必要。 |
| [ゲーム](./games.md) | [日食を狙ってシャッターを切るゲームを作る](./first-game.md) | 窓を開くには`window`機能付きのデスクトップ版。 |
| [音楽](./music.md) | [和音の音色を聴き比べ、WAVにする](./first-music.md) | WAVにはネイティブ版のCLI。直接再生には`playback`機能も必要。 |
| [動画](./video.md) | [蛍の飛ぶ様子を3秒のMP4にする](./first-video.md) | 組版環境と動画用のPython環境、FFmpegなど。台詞には音声合成も必要。 |
| [データ分析](./matrices.md) | [3つの部屋の反響を測った結果をPDFで比べる](./first-chart.md) | 数値の計算にはCLI。PDFには組版用のフォントも必要。 |
| [音楽と動画](./video.md) | [ベルが鳴るたびに波紋を広げる](./first-sync.md) | 動画と同じ環境。音声合成は不要。 |

## 目的から探す

| やりたいこと | 調べる項目 |
| --- | --- |
| 1行だけ試す、型を見る、テストする | [`run`、`repl`、`check --types`、`test`](./cli.md) |
| 改行して式を続ける、説明を残す | [字下げ、コメント、文書コメント](./syntax.md) |
| 関数に引数を渡す、処理をつなぐ | [関数、ラムダ、部分適用、名前付き引数](./functions.md) |
| 計算の順序を確かめる | [演算子の優先順位と空白](./operators.md) |
| 値をまとめる、形ごとに取り出す | [型、`record`、`struct`、`enum`、`case`](./types.md) |
| 繰り返す、途中で抜ける、値を更新する | [`if`、`for`、`return`、参照](./control.md) |
| 別のファイルから名前を読み込む | [`mod`、`use`、`my`、`our`、`pub`](./modules.md) |
| 型ごとに同じ操作を実装する | [`role`、`impl`、`where`、`derives`](./roles.md) |
| 答えを列挙する、操作の続きを制御する | [`each`、`guard`、`act`、`catch`](./effects.md) |
| 要素を変換する、合計する、重複を除く | [リスト、範囲、`map`、`fold`、集合](./collections.md) |
| 値がない場合や失敗を扱う | [`opt`、`result`、`error`、`fail`](./errors.md) |
| 文字列を分割する、JSONを読む | [文字列、正規表現、JSON](./text.md) |
| 入力の一部を取り出す | [パーサー、`rule`、`read_prefix`](./parsers.md) |
| 行列を掛ける、CSVを集計する | [配列、ベクトル、統計、欠損値](./numeric.md) |
| 表を結合する、店舗別に売上を集計する | [データフレーム、`join_left`、`grouped`](./dataframes.md) |
| 列のIDを照合する、主成分を求める | [ID付きの行列、疎行列、主成分分析](./matrices.md) |
| ゲームで動く絵をクリックする | [スプライト、カメラと座標変換](./sprites.md) |
| 設定やファイルを読む、用途に合うライブラリを探す | [標準ライブラリと用途別の実例](./library.md) |

## 記号から探す

同じ記号でも、書く場所によって働きが変わる。

| 記号 | 読み方 |
| --- | --- |
| `:` | [`say: x + y`は式全体を渡す](./functions.md)。[`x: int`は型を指定する](./types.md)。 |
| `::`、`.` | [`m::name`はモジュールの中の名前](./modules.md)。[`x.name`は値の項目やメソッド](./roles.md)。 |
| `$`、`&` | [`$x`で値を読み、`&x = 3`で更新する](./control.md)。 |
| `..`、`..<` | [`1..3`は3を含み、`1..<3`は3を含まない](./collections.md)。[`record`では`..`で項目を補う](./types.md)。 |
| `\`、`->`、`\|` | [`\x -> x + 1`は関数を作り、`3 \| f`は3を関数に渡す](./functions.md)。 |
| `[ ]` | [`[1, 2]`は値の並び](./collections.md)。[`[out] ()`の`[out]`はエフェクト行](./effects.md)。 |
| `%{ }`、`~"..."` | [値を文字列に埋め込む](./text.md)。[文字列から値を取り出す](./parsers.md)。 |

## 例の読み方と対象範囲

標準出力を示した例は一つずつ`main.yu`に保存して`yulang run main.yu`で実行できる。
直後の出力と見比べると、どの値をどの順序で表示するかを確かめられる。
PDFやWAVなどを書き出す例や、窓を開く例は、各節の手順に従う。
ファイルを読む例では、指定した入力ファイルも用意する。

初めて書くときは[ガイド](https://yulang.momota.pw/ja/guide/)、公開宣言を調べるときは[索引の読み方](./library.md)を参照。
プレビュー版では構文や型の表示が変わることがある。
言語の規則とその確定状況は[日本語の仕様](https://github.com/momota1029/yulang/tree/main/spec)にある。
