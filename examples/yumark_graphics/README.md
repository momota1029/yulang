# 一つの波から花を描く

[原稿](main.yu)の `my frequency = 4` を `3` に変えると、八弁の花が三弁になる。
上の図は `wave` の値を半径、下のグラフは同じ値を高さに使う。最後の図は計算の手順を示す。
一つの関数を変えて、どの図が変わるかを確かめられる。

## 組版する

リポジトリのルートで実行する。標準書体は `YUMARK_FONTS`、インストール先、
TeX 環境の順に探す。`YUMARK_FONTS` に指定するディレクトリには
`latinmodern-math.otf`、`HaranoAjiMincho-Regular.otf`、`HaranoAjiGothic-Medium.otf` を置く。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
out=${CARGO_TARGET_DIR:-target}
src=examples/yumark_graphics/main.yu
"$out/release/yulang" -o "$out/flowers.pdf" "$src"
"$out/release/examples/math_pdf" --html "$src" "$out/flowers.html"
```

同じ版からビルドした Playground の Yumark で `main.yu` を原稿全体と入れ替えると、
編集しながら紙面を確認できる。作例は一ファイルで完結する。

## 本文に図を置く

[小さい例](direct.yu)では `std::mark::format`、`std::mark::jlreq`、
`std::mark::drawing`、`std::mark::diagram` を開き、次の一段落を置く。

```yulang
\drawing(24000, 12000, {
    my a = node 4000 3000 "A"
    my b = node 20000 9000 "B"
    arrow a b "f"
    draw:circle(pt(1000/3, 400.5), 120)
    paint pen(width=1/4, ink 9 18 29): arc(pt(13000,7200),3000,-180,215)
})
```

幅と高さは書体の大きさに比例する。1000 が 1 em で、上の図は幅 24 em、高さ 12 em。
左上が原点で、右に x、下に y が増える。正の角度は時計回りの度数。
`1000/3` も `400.5` も `float` で計算し、描画座標と線幅には単位未満の値も残る。
本文が 12 pt なら `width=1/4` は 0.003 pt と細い。普通の線には既定の 60 が使える。

[変換の例](scopes.yu)のように、図を名前に束縛してから本文に `\example;` と置くこともできる。
`drawing` の中身が一つだけなら `drawing 24000 12000: draw:circle(p, r)` と書ける。
波括弧の中が `draw:式` 一つだけだとレコードのフィールドと紛らわしい。
直接埋め込むときは `{ draw(circle(p, r)) }` と呼ぶ。

## 図形を作り、描く

| 使うモジュール | 操作 |
| --- | --- |
| [drawing](../../lib/std/mark/drawing.yu) | `pt`、`offset`、`between`、`polar` が点を返す。線は `line`、`polyline`、`bezier`、`quadratic`、`arc`、閉じた形は `polygon`、`rect`、`circle`、`ellipse`。 |
| [diagram](../../lib/std/mark/diagram.yu) | `node` と `round_node` は円、`box_node` は長方形を描いて頂点を返す。`pin` は位置だけの頂点。`arrow`、`connect` が輪郭同士を結ぶ。 |
| [plot](../../lib/std/mark/plot.yu) | `plot_area` に左上・右下・データの最小点・最大点を渡す。データの y 軸は上向き。`axes`、`grid_lines`、`x_tick`、`y_tick` が軸と目盛りを描く。 |

図形の値は何度でも使える。`draw` は現在のペンで描き、`paint` はペンを指定して描く。
`fill` は色だけで塗る。線と塗りを同時に使うときは `pen(width=65, fill=just tint, ocean)` のように書く。
色は `ink 0 105 116` のように各成分 0〜255 で指定し、破線は `dash` と `gap` に正の長さを渡す。
図形を組み合わせるには `path [move_to p, line_to q, curve_to u v r, close_path]` を使う。
`arc` の最後の引数は符号付きの回転量で、一周まで指定できる。

`scope` は点と文字の位置を変換する。線幅、破線の長さ、文字の大きさと向きは保つ。
`compose m n` では `n` を先に適用する。回転の中心を変えるには `around p:rotate 30` を使う。
`scope` も `with_pen` も入れ子にでき、外に出ると以前の設定に戻る。

`anchor v 30` は中心から 30 度方向の輪郭の点。`north`、`east`、`south`、`west` も使える。
`connect(bend=4400, lift=660, a, b, "向き")` は弦の中点から制御点をずらし、曲線と文字を描く。
`head=0` で矢じりを省き、空文字列で文字を省く。`text_at` は任意の点に一行の文字列を置く。
`align` は `"start"`、`"center"`、`"end"` から選ぶ。
`text_at(turn=-90, pt(700,5000), "Height")` は指定した点を中心に一行を反時計回りに 90 度回す。
`turn` はその文字列にだけ作用する。次のラベルには影響しない。

`samples n lo hi f` は区間を n 分割し、両端を含む n+1 個の点を返す。
`graph g n f` は横軸の全域で関数を描く。`graph_on(g, lo, hi, n, f)` は
横軸の中の区間 `lo` から `hi` だけを n 分割して描く。両端はその区間に含まれ、
関数を区間外で評価しない。`series g points` は点列を折れ線の値にする。
`scatter` は点列をその場で描く。折れ線を途切れさせたい場所では列を分ける。
`sin_rad`、`cos_rad` はラジアン、`sin_deg`、`cos_deg` は度数で引数を取る。

## 軸と凡例を付けたグラフ

[二つの曲線の比較](comparison.yu)では `std::mark::plot` を開き、
`framed_plot` に横軸、縦軸、枠内を描く関数を渡す。
横軸は −2.4 から 2.4 まで、曲線は −2 から 2 までとし、左右に 0.4 ずつ空きを取る。
青い曲線の `graph_on(frame, -2, 2, 100, …)` を `graph_on(frame, -1, 1, 100, …)`
にすると、同じ縮尺のまま中央の区間だけを描く。
`-2.0` を `-3.0` に変えると青い山の幅が狭くなり、山の高さは変わらない。
続いて `"狭い曲線"` を書き換えると凡例の幅が変わる。データの範囲と枠の寸法は保たれる。

- `width` と `height` は目盛りや軸名の余白を除いた枠の内寸で、単位は PDF ポイント。
  `em` は図を置く本文の 1 em を同じ単位で指定する。既定値は 10。11 ポイントの原稿なら `em=11` を渡す。
- `numeric_axis(label = "高さ", 0, 1.1, [0.0, 0.5, 1.0])` は数値をそのまま目盛りにする。
  表記を選ぶには `plot_axis(0, 1, [(0.0,"0%"), (0.5,"50%"), (1.0,"100%")])` を使う。
  縦軸の名前は左側に沿わせる。幅の見積もりが枠の高さを超える場合は上に置く。
- `line_key` と `dot_key` は線と点の凡例を作る。`plot_legend` の `at` は枠の左下を
  `pt(0,0)`、右上を `pt(1,1)` とした相対位置。既定では凡例の右上、`left=true` なら左上がこの位置に来る。
- `legend outside plot` が出たら、凡例の位置か文字の大きさを変える。
  横幅は文字の種類から見積もるので、書体によっては文字の間隔も出力で確認する。

## 図が収まらないとき

- 線の両側に線幅の半分以上の余裕を取る。円弧は三次曲線で近似するため、回転した円にも少し余裕を取る。
- `insufficient space for diagram connection` なら、頂点を離すか `head` を小さくする。
- `plot needs a positive sample count` なら分割数を 1 以上にする。
- 文字には本文の書体を使う。印刷とプレビューでは字形の寸法も検査する。HTML はブラウザの書体で描くので、文字のために取る余白には特に注意する。

[回帰検査](../../tools/census/yumark_graphics.py)には Python と pypdf を使う。

```sh
python3 -B tools/census/yumark_graphics.py "$out/release/examples/math_pdf"
```
