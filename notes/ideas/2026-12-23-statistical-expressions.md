# 列をまとめたレコードで表を扱う

Status は相談中。2026-12-23 の設計者の相談に対する [実行できる試作](2026-12-23-statistical-expressions.yu)。
下の試作は既存のレコード、射影、分解、演算子のメソッドを使う。
[12 月 26 日の作例](2026-12-26-model-formula/main.yu)では `~` を取り込み、二つの式を比較する。

## この表で何を調べるか

[モデルの例](../../examples/stats/model_data.md)から欠測のない 8 行を取る。
たとえば 1 行を 1 株の植物、x を日照時間、y を重さ、group を肥料の種類と読む。
同じ日照時間で重さがどう違うか、日照が 1 時間延びたときの増加量にも差があるかを調べたい。

| 日照時間 x | 肥料 A の重さ | 肥料 B の重さ |
| --- | --- | --- |
| 0 | 3 | 1 |
| 1 | 5 | 4 |
| 2 | 7 | 7 |
| 3 | 9 | 10 |

Yulang では、表を 3 本の列を持つレコードとして書ける。
同じ添字の値が同じ株に対応する。`"A"` と `"B"` は観測値で、列名はレコードの項目名である。

```yulang
my train = {
    y:[3.0,1,5,4,7,7,9,10],
    x:numeric [0.0,0,1,1,2,2,3,3],
    group:["A","B","A","B","A","B","A","B"]
}

my data = train | filter (train.x > 0.0)
say data.{y, group}
my fit =
    my {y, x, group} = data
    model y (x * group)
say fit.coefficients
```

1. **行を選ぶ。** `train.x > 0.0` は最初の 2 件だけが偽の真偽値リストを作る。
   `filter` はこのリストを全列に適用し、同じ 6 株を残す。
2. **列を選ぶ。** `data.{y, group}` は重さと肥料だけを持つレコードを返す。
   元の data には x が残る。表示順まで指定するなら `data.(group, y)` はその順の組を返す。
3. **列を変数に束縛する。** `my {y, x, group} = data` で、式の中の x は `data.x` を指す。
   変数の有効範囲も同名の変数の扱いも通常の Yulang と同じ。列を探すための特別なスコープは要らない。
4. **モデルを作る。** `model y (x * group)` が、後の作例の `y ~ x by group` に対応する。
   左側の y が説明したい量。右側には x の効果、群による差、群による傾きの差を含める。

出力は `[3.0, 2.0, -2.0, 1.0]`。最初の 2 項で A の直線 `3 + 2x` を作る。
後の 2 項は B での切片と傾きの差なので、B の直線は `(3 - 2) + (2 + 1)x = 1 + 3x`。
x が 2 のときは両方とも 7 になり、x が 3 のときには B が 1 大きい。

## 何が既に書けるか

`numeric` は試作内の関数で、数値列を `measurement` に包む。
この型の `gt` は各要素をしきい値と比べる。`mul` は因子を符号化し、
[既存の cross_features](../../lib/std/stats/design.yu) で主効果と交互作用を作る。
通常の数値の積は従来どおり。式を文字列に変換して解釈する工程はない。

1 行ずつ扱うなら、次のように名前付き構造体のリストにもできる。

```yulang
use std::stats::*
struct obs {y:float, x:float, group:str}
my rows = [obs {y:3.0,x:0.0,group:"A"},obs {y:5.0,x:1.0,group:"B"}]
my keep = rows.map: \r -> r.x > 0.0
my data = select keep rows
say: data.map: \r -> r.(group,y,x)
```

この例を匿名レコードのリストで書くと、現在の処理系では `rows.map` が型エラーになる。
名前付きの `obs` では `[(B, 5.0, 1.0)]` が得られる。
この場合、`r.x` は 1 株の日照時間。列のレコードなら `data.x` が日照時間の列全体になる。
統計関数には列を渡すことが多く、列のレコードなら射影と分解でそのまま取り出せる。

## 同じ 8 株に二通りの直線を当てはめる（12 月 26 日の試作）

[式とデータ](2026-12-26-model-formula/plants.yu)で `x` は `numeric`、`group` は `categorical` で作る。
どちらも説明変数の列をまとめた値で、`y` は重さのリストのまま渡す。

```yulang
pub parallel {y, x, group} = y ~ x plus group
pub separate {y, x, group} = y ~ x by group
```

日照 3 時間の推定値は、傾きをそろえると A が 9.75 g、B が 9.25 g。
肥料ごとに傾きを求めると A が 9 g、B が 10 g になり、重さの順が逆になる。
[原稿](2026-12-26-model-formula/paper.yu)では `\compare(plants)` が各式に一度ずつ `lm` を適用し、
その結果を[左右の図](2026-12-26-model-formula/chart.yu)と本文で共有する。

```sh
dir=notes/ideas/2026-12-26-model-formula
yulang test "$dir/main.yu"
yulang run "$dir/main.yu"
yulang -o formula.pdf "$dir/paper.yu"
```

[この試作の演算子](2026-12-26-model-formula/models.yu)のうち、`plus` は項を並べ、`by` はさらに交互作用を加える。
`like (+)` と `like (*)` で結合力を指定し、`x plus z by group` では `z by group` が先にまとまる。
`~` は `like (==)` で、応答と行列を持つ値を返す。
`my varying = separate plants` とすれば、同じ値を `varying.fit lm` と `varying.fit: ridge 1.0` に使える。
別の表には `parallel` や `separate` を適用し直す。
本文と端末の表示には `std::mark::stats::cell_label` を使い、線は丸める前の値で描く。

同じ項は最初の位置に一つ残す。`x plus x by group` と `x by group plus group by x` は
どちらも日照、肥料、両者の交互作用の順になる。`x by x` は日照だけを残す。
二乗を加えるには、元の日照時間から `my squared = numeric: hours.map: \v -> v * v` を作り、`x plus squared` と書く。

`numeric` と `categorical` は、呼ばれるたびにモジュール内の参照 `$next_id` を更新して列に番号を振る。
別名で参照しても番号は変わらず、同じ観測値から別々に作った列は区別できる。
一つの項に含まれる列番号の集合で重複を判定し、因子の対比列はまとめて残す。
核では[§3c.6 の局所参照とそのハンドラ](../../spec/03c-control.md)、関数適用、レコード構築に対応する。

## 試作の範囲と次の相談

- この例の `filter` は 3 項目を明記している。列を増やしたとき、レコードの全項目へ
  同じ行選択を適用する処理をどう共通化するかは残る。
- `model` の対象は欠測のない数値列 1 本と因子 1 本の組。実行時に見出しが分かる CSV を
  どの宣言からレコードに変換するかは別に考える。欠測の扱い、学習時の水準や予測時の列の対応は
  [model_frame と table_design](../../lib/std/stats/model_data.yu) が既に持っており、試作には移していない。
- 作図と日照 3 時間の比較には、この 8 行を A、B の順に並べた表を使う。
  逐次検定の項の順序は未決定。
