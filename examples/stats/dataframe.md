# 型付きの表を列ごとに扱う

[統計ライブラリの入口](README.md) ／ [店舗表を結合して予測する例](dataframe.yu) ／ [文字列の表を使う場合](preparation.md) ／ [検査と計測](../../notes/verification/2026-12-26-dataframe.md) ／ [前後の行の検査](../../notes/verification/2026-12-26-dataframe-offsets.md)

## 読み込みと列の選択　`std::stats::dataframe`

`delimited_frame sep schema text` は [`delimited`](README.md) の規則で見出しとセルを読み、
各列を一度だけ変換する。手元に見出し付きの `list (list str)` があれば `typed_frame schema table` を使う。
列の型は `column_kind` の値で位置順に渡す。行と列は 0 始まりで、見出しは行に数えない。
ファイルを使うときは [CLI からパスを受け取る例](airquality.yu)と同じように `path` を作り、
`delimited_frame "," schema: std::io::file::read_text path` と書く。入力全体をメモリに読み込む。

```yulang
use std::stats::dataframe::*
use std::stats::*

my schema = [int_type, str_type, bool_type, float_type]
my d = delimited_frame "," schema "id,area,paid,price\n101,北,true,3.5\n102,南,0,NA\n103,北,1,0"
my price:float_series = d.floats 3
my high = d.filter_rows: price.matching: \x -> x > 2.0
my cost = price.map_present: \x -> x*1.5
my priced = d.with_column: cost.as_column "total"
say: (high.ints 0).required
say: (priced.floats 4).options
say: mean price.observed
```

| 指定 | 取り出し方 | 結果 | 入力 |
| --- | --- | --- | --- |
| `int_type` | `d.ints j`、`frame_ints j d` | `int_series` | 整数。小数表記も元の値が割り切れる場合は可。大きな ID も整数のまま保持 |
| `float_type` | `d.floats j`、`frame_floats j d` | `float_series` | 有限の浮動小数点数 |
| `bool_type` | `d.bools j`、`frame_bools j d` | `bool_series` | `true`、`TRUE`、`1` または `false`、`FALSE`、`0` |
| `str_type` | `d.strings j`、`frame_strings j d` | `str_series` | テキスト |

どの列も読み込み時の空欄と `NA` は欠損になる。不正な数値や真偽値は、ほかの列が欠損している行でもエラーになる。
列の型を取り違えた場合もそこで止まる。列名とセルの文字列を式として解釈する処理はない。

`data_frame` は `nrows`、`ncols`、`names`、`schema` を持つ。`d.column_at j` または
`frame_column_at j d` は名前と型を含む `frame_column` を返す。
上の表の各系列は値の `array` と同じ長さの `present:array bool` を持つ。
`present[i]` が偽なら `values[i]` は計算に使わない。
系列を直接組み立てた場合も、値とマスクの長さが違えば値の取得や変換の前に中止する。

- `c.at i` と `c.options` は欠損を `nil`、観測値を `just` で返す。`c.missing_count` は欠損数。
- `c.required` は欠損があれば中止する。`c.filled x` は同じ型の値で補い、`c.observed` は観測値だけを元の順で返す。
- `c.matching f` は観測値だけを判定し、欠損位置を偽にしたマスクを返す。
  `c.map_present f` は観測値だけを同じ型に変換する。`c.as_column name` でマスクごと表の列に戻せる。
- 型を変えるときは `map_int c f`、`map_float c f`、`map_bool c f`、`map_str c f` で
  結果の要素型を指定する。いずれも元の欠損位置を保つ。`map_bool` で作った真偽値の系列は
  判定できない行を欠損のまま `if_else` に渡せる。
- `c.zip_present other f` は同じ位置の 2 値を左から順に引数として渡し、`c` と同じ型の系列を返す。
  片方でも欠損ならその位置は欠損とし、両方を観測した行だけを先頭から 1 回ずつ計算する。
  入力の要素型は互いに異なってもよい。長さが違う場合は計算の前に中止する。
- 入力と異なる型の結果が必要な場合は `zip_int a b f`、`zip_float a b f`、`zip_bool a b f`、
  `zip_str a b f` で結果の要素型を指定する。いずれも行番号で対応づける。
  別々の表のキーを照合するには、先に `std::stats::frame_join` の結合で行をそろえる。
- `a.coalesce b` と `coalesce a b` は、左の観測値を優先し、左が欠損の行だけ右の値を使う。
  両方が欠損の行は欠損のまま残る。0、偽、観測された空文字列も左の値として扱う。
- `test.if_else a b` と `if_else test a b` は、真偽値の系列 `test` が真の行で左、偽の行で右を選ぶ。
  条件か選んだ側の値が欠損なら、もう一方の観測値があっても結果は欠損になる。
  `coalesce` と `if_else` は、左右の系列が同じ要素型で、条件を含む各系列の長さが一致する場合に使える。

### 2 列から新しい列を作る

特価があればそれを使い、欠損のときだけ通常価格を使う。単価が 0 の行でも、数量が分かれば
金額は 0 になる。数量が欠けた行では、掛け算も後の判定も行わない。

```yulang
use std::stats::dataframe::{dataframe, opt_int_column, int_column, map_bool, map_str}

my qty = opt_int_column "qty" [just 3,just 2,nil]
my offer = opt_int_column "offer" [just 0,nil,just 50]
my d = dataframe [qty,offer,int_column "regular" [90,80,60]]
my price = (d.ints 1).coalesce: d.ints 2
my total = (d.ints 0).zip_present price: \n p -> n*p
my large = map_bool total: \v -> v > 100
my label = map_str large: \yes -> if yes: "大" else: "小"
say: total.options
say: label.options
```

金額は `[just 0, just 160, nil]`、区分は `[just "小", just "大", nil]` になる。
[在庫を照合して請求額を決める例](derived_columns.yu)では、`zip_bool` で数量と在庫を比べ、
`if_else` で出荷分と在庫不足の注文を分ける。出荷できるか分からない注文は金額も空欄になる。

### 前後の行を比べる

`lag` は現在の行から指定した行数だけ前を、`lead` は後を参照する。出力の行数は変わらない。
この例では `lag` に `prior` という別名を付ける。次の値が今より小さいかを調べるには、
`lead` で取り出した値を `zip_bool` で今の値と比べる。

```yulang
use std::stats::dataframe::{dataframe, opt_int_column, lag as prior, zip_bool}

my d = dataframe [opt_int_column "count" [just 10,nil,just 15,just 12,just 12]]
my x = d.ints 0
my later = x.lead 1
my falls = zip_bool x later: \now after -> after < now
say: (prior 1 x).options
say: later.options
say: (x.row_diff 1).options
say: (x.changed 1).options
say: falls.options
```

| 今の値 | 1 行前 | 1 行後 | 1 行前との差 | 前から変わったか | 次に下がるか |
| --- | --- | --- | --- | --- | --- |
| 10 | 欠損 | 欠損 | 欠損 | 欠損 | 欠損 |
| 欠損 | 10 | 15 | 欠損 | 欠損 | 欠損 |
| 15 | 欠損 | 12 | 欠損 | 欠損 | 真 |
| 12 | 15 | 12 | −3 | 真 | 偽 |
| 12 | 12 | 欠損 | 0 | 偽 | 欠損 |

途中の欠損も 1 行に数える。15 の直前が欠損なので、1 行前との差も欠損になる。
`x.row_diff 2` なら同じ位置の結果は `15 - 10` で 5 になる。

| メソッド | 関数 | 対象と結果 |
| --- | --- | --- |
| `x.lag k` | `lag k x` | 系列または表の `k` 行前。範囲外は欠損 |
| `x.lead k` | `lead k x` | 系列または表の `k` 行後。範囲外は欠損 |
| `c.row_diff k` | `row_diff k c` | 整数列または浮動小数点列の現在値から `k` 行前の値を引く。結果も同じ型 |
| `c.changed k` | `changed k c` | 4 種類の系列で、現在値と `k` 行前の値が異なるかを表す `bool_series` |

`k` は 0 以上の整数。0 なら同じ行を参照し、負なら中止する。表を渡すと列名と型を保ち、
全部の列を同じ行から取り出す。差と変化の判定は両方の値がそろった行だけに結果を返す。
[時系列の `diff k xs`](../../lib/std/stats/series.yu) は `k` 行前の値がある位置から差を並べたリストを返す。
元の表に列を追加するときは、先頭の `k` 行を欠損として残す `row_diff` を使う。

[前後の値から欠損を補う例](isolated_gaps.yu)では、等間隔の記録で `x.lag 1` と `x.lead 1` を
`zip_present` で組み合わせ、両隣の平均を求める。元の列の欠損だけを `coalesce` で補うので、
実測の 0 は変わらない。連続する欠損と両端の欠損はそのまま残る。

### その行までの合計や平均を求める

入力順に、現在の行を含めて計算する。欠損行では計算を進めず、結果も欠損にする。
観測件数だけは欠損行でも分かるので、直前の件数を返す。まだ観測がなければ 0 になる。

```yulang
use std::stats::dataframe::{dataframe, opt_int_column, running_mean}

my d = dataframe [opt_int_column "change" [just 3,nil,just 5,just -2]]
my x = d.ints 0
say: x.running_sum.options
say: x.running_count.required
say: (x | running_mean).options
my balance = x.scan_present 100: \s change -> s+change
say: balance.options
```

合計は `[just 3, nil, just 8, just 6]`、件数は `[1,1,2,3]` となる。
初期残高 100 から計算した残高は `[just 103, nil, just 108, just 106]`。
初期値そのものは出力しない。

| メソッド | 関数 | 入力と出力 |
| --- | --- | --- |
| `c.running_sum` | `running_sum c` | 整数列・浮動小数点列の累計。入力と同じ型 |
| `c.running_min` | `running_min c` | ここまでの最小値。数値列の型を保つ |
| `c.running_max` | `running_max c` | ここまでの最大値。数値列の型を保つ |
| `c.running_mean` | `running_mean c` | ここまでの観測値の平均。`float_series` を返す |
| `c.running_count` | `running_count c` | 4 種類の系列で観測件数を数え、欠損のない `int_series` を返す |
| `c.scan_present seed f` | `scan_present seed f c` | 4 種類の系列で、観測ごとに `f 累積値 観測値` を計算する。初期値と結果は入力の要素と同じ型 |

整数の合計は平均を求める割り算まで整数のまま保持する。浮動小数点の合計には補償和を使う。
浮動小数点の合計が有限の範囲を超える行があれば `running_sum` は中止する。
`running_mean` は合計があふれても平均を計算できる。整数列の平均自体が浮動小数点の範囲を超える場合は中止する。

文字列や真偽値の列に数値専用の関数を使うと、型検査で内部の関数名
（`sum_by`、`mean_by`、`extreme_by`）が見つからないと表示されることがある。
観測の有無を数えるときは `running_count` を使う。
真の個数を数えるには、例えば `map_int flags: \b -> if b: 1 else: 0` で整数列に変換してから合計する。

### 欠損の長さを測って値を補う

前のラベルを少しの間だけ使うなら `carry_forward_limit`、両端の観測から途中の値を推定するなら
`interpolate_rows` または `interpolate_at` を使う。どの関数も元の列を保ち、同じ行数、同じ行順で結果を返す。

```yulang
use std::stats::dataframe::{dataframe, int_column, opt_int_column, carry_forward_limit}

my d = dataframe [int_column "minute" [0,1,2,5,7,8],
    opt_int_column "x" [nil,just 10,nil,nil,just 22,nil]]
my x = d.ints 1
say: x.gap_size.required
say: (x | carry_forward_limit 1).options
say: x.interpolate_rows.options
say: (x.interpolate_at (d.ints 0)).options
```

1 分と 7 分の観測値が 10 と 22 のとき、2 分と 5 分の値を求める。
行を等間隔と見なすと 14 と 18、実際の時刻を使うと 12 と 18 になる。
両端の欠損は補間しない。`carry_forward_limit 1` は 2 分と 8 分の行にだけ直前の観測値を転記する。

| メソッド | 関数 | 結果 |
| --- | --- | --- |
| `c.carry_forward` | `carry_forward c` | 欠損を前の一番近い観測で補う |
| `c.carry_backward` | `carry_backward c` | 欠損を後の一番近い観測で補う |
| `c.carry_forward_limit k` | `carry_forward_limit k c` | 観測の直後から最大 `k` 行を補う |
| `c.carry_backward_limit k` | `carry_backward_limit k c` | 観測の直前から最大 `k` 行を補う |
| `c.rows_since_present` | `rows_since_present c` | 前の観測から何行進んだか。観測行は 0 |
| `c.rows_until_present` | `rows_until_present c` | 次の観測まであと何行か。観測行は 0 |
| `c.gap_size` | `gap_size c` | その行を含む連続した欠損の行数。観測行は 0 |
| `c.interpolate_rows` | `interpolate_rows c` | 行の間隔を等しいと見なして線形補間する |
| `c.interpolate_at t` | `interpolate_at t c` | 座標列 `t` の間隔に応じて線形補間する |

引き継ぎと行数の計算には整数・浮動小数点・文字列・真偽値のどの系列も使える。
引き継ぎは元の型を保つ。空文字列、`false`、0 はいずれも観測値になり得る。
指定した方向に観測がなければ、引き継いだ値もそこまでの行数も欠損になる。
上限 `k` は元の観測から数える。0 では元の観測と欠損の位置を保つ。負の値を渡すと中止する。

行数を返す 3 関数の結果は `int_series`。`gap_size` は両端の欠損も数えるので、結果に欠損がない。
上の例では `[1,0,2,2,0,1]` となる。長い欠損を丸ごと残したい場合は、
[短い区間だけを補う例](short_gaps.yu)のように、`gap_size` を使って補間結果を採用する行を選ぶ。

補間は整数列と浮動小数点列を受け取り、元の観測も含めて `float_series` を返す。
大きな整数の観測値は結果の列では丸められることがある。補間の計算には丸める前の整数を使う。
浮動小数点数に変換した観測値が非有限値になれば中止する。

座標列には同じ長さの整数列か浮動小数点列を渡す。補間する行がなくても、
座標の欠損、非有限値、重複、逆順があれば中止する。並べ替えは行わない。
文字列や真偽値を渡したときは、型検査で `linear_data` や
`axis_for` が見つからないと表示されることがある。

次の観測や欠損の終わりは、その時点では分からない。時系列の予測には、前の観測だけで計算できる
`carry_forward` や `rows_since_present` が使える。線形補間や後ろからの引き継ぎ、
`rows_until_present`、`gap_size` を使うと、特徴量に未来の情報が入ることがある。

文字列の表から `numeric_column` で取り出した列の補完には、
[`forward_fill`、`backward_fill`、`interpolate_missing`](preparation.md) を使う。

### 列から組み立てる

`dataframe columns` は 1 列以上、空でない一意な列名、各列の長さの一致を確認する。行数は 0 でもよい。
`int_column`、`float_column`、`bool_column`、`str_column` は名前と値を受け取る。
`masked_int_column`、`masked_float_column`、`masked_bool_column`、`masked_str_column` は第 3 引数に
観測位置のマスクを受け取る。直接作った文字列の列では `"NA"` や `""` も値として保持できる。
`opt_int_column`、`opt_float_column`、`opt_bool_column`、`opt_str_column` なら、
`opt_int_column "id" [just 10,nil,just 12]` のように名前と `opt` の列を渡せる。

```yulang
use std::stats::dataframe::*

my keys = int_column "id" [10,11,12]
my good = masked_bool_column "ok" [true,false,false] [true,true,false]
my labels = str_column "label" ["NA","","c"]
my d = dataframe [keys,good,labels]
my sample = (d.drop_missing [1]).take_rows [1,0,1]
say: (sample.bools 1).options
say: (sample.strings 2).required
say: (d.bools 1).filled true
```

どの操作も元の表を残す。複数の列番号を指定する場合は、重複のない 1 列以上を渡す。

| メソッド | 関数 | 動作 |
| --- | --- | --- |
| `d.select_columns_at js` | `select_frame_columns js d` | 指定順に列を選択 |
| `d.take_rows ids` | `take_frame_rows ids d` | 指定順に行を抽出。同じ行を繰り返しても空のリストでもよい |
| `d.filter_rows mask` | `filter_frame_rows mask d` | 行数と同じ長さの真偽値で選択 |
| `d.complete_mask js` | `frame_complete_mask js d` | 指定した列のすべてに値がある行を真にする |
| `d.drop_missing js` | `drop_frame_missing js d` | 上のマスクで行を絞る |
| `d.with_column col` | `with_frame_column col d` | 同名なら元の位置に置換し、新しい列なら末尾に追加 |
| `d.rename_column j name` | `rename_frame_column j name d` | 位置を保って改名 |
| `a.bind_rows b` | `bind_frame_rows a b` | 列名で右を並べ替えて縦に連結。列名の集合と対応する型が同じ場合に使う |
| `a.bind_columns b` | `bind_frame_columns a b` | 行数が同じで列名が重ならない表を横に連結 |

### CSV・TSV に書き出す

`d.format_delimited sep` または `format_frame sep d` は見出し付きのテキストを返す。
区切りは `","` や `"\t"` など 1 バイトの ASCII 文字で、引用符と改行は使えない。
[従来の表](preparation.md)と同じ方法で全セルを引用し、セル内の引用符、改行、両端の空白を保つ。
見出し付きの文字列の表そのものが必要なら `d.as_table` または `frame_table d` を使う。

```yulang
use std::stats::dataframe::*

my x = dataframe [int_column "id" [7,8],opt_str_column "city" [just "川,海",nil]]
my text = x.format_delimited ","
my back = delimited_frame "," x.schema text
say: text
say: (back.strings 1).options
```

型情報はテキストに含まれない。読み戻すときは同じ `schema` を渡す。
欠損は空欄になる。文字列として観測された `""` と `"NA"` はこの読み込み規則では欠損と区別できないため、
書き出しを中止する。数値は表示の桁を保持し、必要なら指数表記にする。
指数表記でも数値の入力上限に収まらない整数はエラーになる。

### 数値行列と欠損補完

整数と浮動小数点数の列を選んで、[相関・補完](preparation.md)やモデルに渡す。
ここで作る数値行列には浮動小数点数を使う。識別子の照合には元の整数列を使う。

```yulang
use std::stats::*
use std::stats::dataframe::*
use std::stats::methods::*

my train = delimited_frame "," [int_type,float_type] "x,y\n1,2\n3,NA\nNA,6\n8,8"
my pairs = (train.numeric_columns_at [0,1]).pairwise_pearson
my fit = train.fit_imputer_at median [0,1]
my test = delimited_frame "," [float_type,int_type,str_type] "y,x,area\nNA,1,南\n41,NA,北"
my out = test.imputed fit
say: pairs.n
say: (train.complete_rows_at [0,1]).indices
say: test.imputed_rows fit
say: (out.floats 0).required
```

- `d.numeric_columns_at js` と `frame_numeric_columns js d` は、列ごとに値とマスクを保つ。
  例えば `pairwise_pearson` は各組に両方の値がある行だけを使う。上の例の件数は対角が 3、ほかは 2 になる。
- `d.complete_rows_at js` と `frame_complete_rows js d` は指定した全列に値のある行の番号 `indices` と数値行列 `rows` を返す。
- `train.fit_imputer_at stat js` と `frame_imputer stat js train` は、学習表の列ごとに観測値を集め、`stat` で補完値を決める。
  観測値がない列があれば中止する。結果は `names` と `fill` を持ち、従来の表の `fit_imputer_at` と共用できる。
- `test.imputed_rows fit` と `frame_imputed_rows fit test` は、列名を照合して学習時の列順で補完済みの行列を返す。
  上の例の結果は `[[1.0,6.0],[3.0,41.0]]`。予測表の値で補完値を計算し直すことはない。
- `test.imputed fit` と `impute_frame fit test` は予測表の列順とほかの列を保つ。
  対象列は、補完前が整数でも浮動小数点数になる。例では最初の列が `y` で、その値は `[6.0,41.0]` になる。

#### 交差検証の中で補完する

[交差検証](preparation.md)に行番号の列を渡すと、各回の学習行から補完値を決められる。
次の例では、`train` だけで決めた中央値を学習表と評価表の両方に適用する。
`outcomes` はその回の学習行に対応する目的変数の列である。

```yulang
use std::stats::*
use std::stats::model::*
use std::stats::dataframe::*
use std::stats::validation::*
use std::stats::metrics::*

my x = opt_int_column "x" [nil,just 3,just 4,nil,nil,just 11,just 8,nil,nil,just 9,nil,just 4,nil]
my z = opt_int_column "z" [just 3,nil,just 8,just 4,just 2,nil,just 6,nil,just 13,just 3,just 2,just 6,just 23]
my d = dataframe [x,z]
my target:list float = [1,5,6,7,9,4,3,7,2,9,1,5,6]
my folds = [0,1,2,0,1,2,0,1,2,0,1,2,0]
my fit_fold train_ids outcomes test_ids =
    my train = d.take_rows train_ids
    my test = d.take_rows test_ids
    my imp = train.fit_imputer_at median [0,1]
    my model = lm (train.imputed_rows imp) outcomes
    predict model (test.imputed_rows imp)
my cv = cross_validate folds fit_fold rmse [..(0..<d.nrows)] target
say: cv.scores
say: cv.mean
```

`cv.scores` は各回の二乗平均平方根誤差、`cv.mean` はその単純平均で、この例では約 2.948 になる。
`cv.predictions` から全行の予測を元の順に取り出せる。

## 並べ替えとグループ集計　`std::stats::frame_groups`

`FrameGrouping` を読み込むと、型付きの表に `grouped`、`runs`、`distinct_on`、`order_by`、`arrange` が使える。
同じグループを使い回すときは `frame_groups` を一度作っておく。

```yulang
use std::stats::dataframe::*
use std::stats::frame_groups::*
use std::stats::order::*

my d = delimited_frame "," [str_type,int_type,float_type] "area,month,total\n北,1,8\n南,1,3\n北,1,2\n南,2,NA"
my g = d.grouped [0,1]
my report = g.summary 2
my mid = g.reduce "median" 2 median
my tagged = d.with_column: g.broadcast mid
say: g.indices
say: (report.floats 5).options
say: (tagged.floats 3).options
say: d.order_by [ascending 1,descending 2]
```

`ascending j` と `descending j` は `sort_key` を作る。`order_frame_rows keys d` は元の行番号の順列、
`arrange_frame keys d` はその順に並べた表を返す。左のキーを優先し、同値なら元の順を保つ。
各キーの欠損位置は昇順・降順ともに末尾。真偽値は偽、真の順で比較する。

`group_frame js d` は指定した列の組を出現順に 0 から番号付けする。
同じ列位置の欠損を一つの値としてまとめ、ほかの列の値が異なれば別の群にする。
`distinct_frame_rows js d` は組ごとの最初の行を元の列構成で残す。

| 操作 | 結果 |
| --- | --- |
| `g.keys`、`g.first`、`g.sizes` | 群ごとのキー表、最初の行番号、欠損も含む行数 |
| `g.codes`、`g.indices` | 各行の群番号、群ごとに元の順で集めた行番号 |
| `g.counts j`、`frame_counts j g` | 列 `j` に値のある行数。文字列や真偽値でも使える |
| `g.summary j`、`summarize_frame j g` | キー表に `n`、`missing`、`sum`、`mean`、`sd`、`min`、`max` を追加 |
| `g.reduce name j f`、`reduce_frame name j f g` | 観測値だけを `list float` にして `f` に渡し、群ごとに 1 個の値を持つ浮動小数点列を作る |
| `g.broadcast col`、`broadcast_frame col g` | 群数と同じ長さの列を元の行に割り当てる。型と欠損も保つ |

`summary` と `reduce` の対象は数値列。観測数が 0 の群では、件数以外の集計値はすべて欠損になり、
`reduce` の関数も呼ばれない。標本標準偏差 `sd` は 2 個以上で計算する。
整数の `sum`、`min`、`max` は整数のまま。平均、標準偏差、`reduce` の入力には浮動小数点数を使う。
キー名と集計列名が重なるときは先に改名する。

### グループごとに前後の行を比べる

同じ計器の直前の記録を探すには、計器の列でグループを作る。
入力順を保つので、計器 A と B が交互に現れても結果をそのまま列に追加できる。

```yulang
use std::stats::dataframe::{delimited_frame, str_type, int_type}
use std::stats::frame_groups::{group_frame, lead_within}

my d = delimited_frame "," [str_type,int_type] "meter,total\nA,100\nB,20\nA,104\nB,27\nA,109"
my g = group_frame [0] d
my x = d.ints 1
my used = g.row_diff 1 x
say: used.options
say: (lead_within 1 x g).options
my report = d.with_column: used.as_column "used"
print: report.format_delimited ","
```

差は `[nil, nil, just 4, just 7, just 5]` になる。各計器の最初の行には前の記録がない。
次の記録は `[just 104, just 27, just 109, nil, nil]` で、各計器の最後の行が欠損になる。
`format_delimited` は最後の行にも改行を付けるので、CSV の出力には改行を足さない
`print` を使う。

| メソッド | 関数 | 使いどころ |
| --- | --- | --- |
| `g.lag k x` | `lag_within k x g` | 同じ群の `k` 行前の系列または表 |
| `g.lead k x` | `lead_within k x g` | 同じ群の `k` 行後の系列または表 |
| `g.row_diff k c` | `row_diff_within k c g` | 同じ群の `k` 行前からの増減 |
| `g.changed k c` | `changed_within k c g` | 同じ群の `k` 行前と比べた値の変化の有無 |

欠損を含むキーも `group_frame` の規則でまとめ、群ごとに入力順で行を数える。
行の対応は `g` を作った時点で決まる。入力には元の表と同じ行順、同じ行数の系列や表を渡す。
行数が違えば中止する。同じ行数のまま順序だけ入れ替えた場合は検出できない。
抽出や並べ替えを行ったら、その結果からグループを作り直す。

- [計器ごとの前日差](meter_readings.yu)では、日付順に並べてから日数の差も求め、
  2 日分の使用量を 1 日分として数えないようにする。
- [状態が変わるまでの時間](state_changes.yu)では、`changed` で同じ状態の繰り返しを除いてから
  `lead` で次の状態と時刻を一緒に取り出す。最後の状態の継続時間は欠損になる。
  状態がすべて既知なので、`switched.filled true` で補うのは各機械の先頭行だけになる。
  状態に欠損があると、その行と次の行の判定も欠損になるので注意する。

### 同じ値が続いた区間ごとに集計する

機械 A が「停止、停止、運転、停止」と動いたとき、停止を 2 区間に分けて集計する。
ほかの機械の行が間にあっても、A の直前の記録と比べる。

```yulang
use std::stats::dataframe::{dataframe, str_column, int_column}
use std::stats::frame_groups::*

my d = dataframe [
    str_column "machine" ["A","B","A","A","B","A"],
    str_column "state" ["停止","運転","停止","運転","運転","停止"],
    int_column "minutes" [3,4,5,2,6,1]]
my by_machine = d.grouped [0]
my periods = by_machine.runs [1]
say: periods.codes
my totals = (periods.summary 2).select_columns_at [0,1,2,4]
print: totals.format_delimited ","
```

区間番号は `[0,1,0,2,1,3]`。集計表には区間が始まった順に 4 行が並ぶ。
A の最初の停止は合計 8 分、最後の停止は 1 分となる。
[運転区間ごとの生産数](state_runs.yu)では、各区間の開始時刻に集計値を並べる。
[雨が続いた日数](rainy_days.yu)では、降水量が正かどうかを表す列を作り、表全体を区切る。
降水量が 0 の日と欠測日を先に除くと、前後の雨が一続きになる。区間を求めてから雨の日だけを抽出する。

| メソッド | 関数 | 境目の決め方 |
| --- | --- | --- |
| `d.runs js` | `group_runs js d` | 表全体で、指定した列の組が直前の行と異なるとき |
| `g.runs js` | `runs_within js g` | 同じ群の直前の行と異なるとき。親のキーに指定した列を追加する |
| `g.split_before mask` | `split_before mask g` | 元の行順で渡した真偽値のうち、真の行から新しい区間を始める。キーは親から引き継ぐ |

先頭行は必ず区間の始まりになる。群があれば各群にこの規則を適用する。
キーの比較は `grouped` と同じで、欠損から欠損への移動では区切らない。
欠損と観測値の間はどちら向きでも区切る。`changed` は片方でも欠損なら判定も欠損になるので、
これを区切りに使う場合は `filled` で扱いを指定する。
追加するキーには親のキーと異なる列名を使う。`mask` には元の行数だけ真偽値を渡す。
結果はいずれも `frame_groups` で、`keys` の同じ値が何度も現れうる。
区間を一意に識別するには `codes`、区間ごとの先頭の行番号を得るには `first` を使う。

### 群や区間の先頭と末尾を取り出す

| メソッド | 関数 | 結果 |
| --- | --- | --- |
| `g.row_index` | `index_within g` | 群の先頭から 0, 1, … と数えた位置 |
| `g.reverse_index` | `reverse_index_within g` | 群の末尾から 0, 1, … と数えた位置 |
| `g.group_size` | `size_within g` | その行が属する群の行数 |
| `g.first_rows k` | `first_rows_within k g` | 各群の先頭から最大 `k` 行を取った表 |
| `g.last_rows k` | `last_rows_within k g` | 各群の末尾から最大 `k` 行を取った表 |

位置と行数は欠損行も含めて数え、元の行に揃った `int_series` として返す。
例えば `periods.row_index.required` は `[0,0,1,0,1,0]`。
行を取り出す場合も元の表の順序を保つ。`k` が 0 なら列構成を保った空の表を返し、負なら中止する。
最初の行と最後の行では群の並びが異なる場合がある。`g.keys` と同じ順序で並ぶのは `g.first_rows 1`。
末尾の行を `g.keys` に対応させる場合は、各群の最後の行番号を `g.indices` から取って `take_rows` に渡す。

### 群や区間ごとに累計を取り直す

各群に初期値を一つずつ用意する。ほかの群の行が途中に入っても、前回までの値を使って計算を続ける。
出力の行順、欠損と数値の扱いは[系列全体での計算](#その行までの合計や平均を求める)と同じ。
`g` と同じ行数、同じ行順の系列 `c` を渡す。

| メソッド | 関数 |
| --- | --- |
| `g.running_sum c` | `running_sum_within c g` |
| `g.running_min c` | `running_min_within c g` |
| `g.running_max c` | `running_max_within c g` |
| `g.running_mean c` | `running_mean_within c g` |
| `g.running_count c` | `running_count_within c g` |
| `g.scan_present c seed f` | `scan_present_within c seed f g` |

`scan_present_within` は元の表の行順に、観測がある行でだけ `f` を 1 回呼ぶ。
`g.runs` や `g.split_before` で分割した後に使うと、同じキーが再び現れても新しい区間の初期値から始める。

- [訪問ごとの利用額](sessions.yu)では、同じ利用者の操作の間隔が 30 分を超えたところで区切り、
  訪問ごとに合計を計算する。列を追加した表から各訪問の最後の行を選ぶため、
  `visits.reverse_index` が 0 の行を抽出する。
- [受付の待ち人数](queue_lengths.yu)では、今の待ち人数に到着人数を加え、応対できる人数を引く。
  負になれば 0 に戻すので、空いていた時間の分を次の時間の人数から引かずに済む。

区間の境界と欠損の扱いを他の実装と照合する手順は、[連続区間と累計の検査](../../notes/verification/2026-12-26-dataframe-runs.md)にまとめた。

### 群や区間の中で欠損を補う

記録が入り交じっていても、同じ群の中だけで前後の観測を探す。他の群の行は距離に含めない。
`g.runs` や `g.split_before` で区切っておけば、同じ群でも別の区間から値を持ち込まない。

```yulang
use std::stats::dataframe::{dataframe, opt_int_column, str_column}
use std::stats::frame_groups::*

my d = dataframe [str_column "site" ["A","B","A","B","A","A"],
    opt_int_column "x" [just 2,nil,nil,just 8,nil,just 5]]
my g = d.grouped [0]
my x = d.ints 1
my shifts = g.split_before [false,false,false,false,true,false]
say: (g.rows_since_present x).options
say: (g.carry_forward x).options
say: (shifts.carry_forward x).options
say: (shifts | carry_backward_within x).options
```

行番号 4 の A は、前回の観測から A の記録だけを数えて 2 行進んだところにある。
場所でまとめると 2 を引き継ぐが、交代の直後として区切ると前の値はなく、次の値は 5 になる。

| メソッド | 関数 |
| --- | --- |
| `g.carry_forward c` | `carry_forward_within c g` |
| `g.carry_backward c` | `carry_backward_within c g` |
| `g.carry_forward_limit k c` | `carry_forward_limit_within k c g` |
| `g.carry_backward_limit k c` | `carry_backward_limit_within k c g` |
| `g.rows_since_present c` | `rows_since_present_within c g` |
| `g.rows_until_present c` | `rows_until_present_within c g` |
| `g.gap_size c` | `gap_size_within c g` |
| `g.interpolate_rows c` | `interpolate_rows_within c g` |
| `g.interpolate_at t c` | `interpolate_at_within t c g` |

`c` と `t` は `g` の元の表と同じ行数、同じ行順で渡す。座標は各群の中で狭義単調増加にする。
別の群では同じ時刻を使ってよい。たとえば 0 列目が機械、1 列目が運転状態なら、
`my periods = (d.grouped [0]).runs [1]` で区切ってから `periods.interpolate_at t x` を使える。
運転を再開するたびに経過時間が 0 に戻っても、停止をまたいで補間することはない。
結果の型と欠損の扱いは[列全体での計算](#欠損の長さを測って値を補う)と同じ。

- [作業台のラベル](label_expiry.yu)では、交代で区切った記録で、ラベルを次の 2 件まで引き継ぐ。
- [次の出発までの待ち時間](next_departure.yu)では、停留所ごとに次の出発時刻を探し、あと何分か、何行先かを比べる。
- [不等間隔の測定値](irregular_readings.yu)では、測定場所ごとに行と時刻の両方で補間する。

欠損の並びを変えて Python、pandas、R と照合する手順は[欠損と補間の検査](../../notes/verification/2026-12-26-dataframe-gaps.md)にまとめた。

## 複数列で結合する　`std::stats::frame_join`

`FrameJoins` のメソッドには左の列番号、右の列番号、右の表の順で渡す。
列名や列順は左右で違ってよい。同じ位置に書いたキーの型は一致させる。
型付きの表では、どれか一つでもキーが欠損していれば、相手の同じ位置が欠損でも一致しない。

```yulang
use std::stats::dataframe::*
use std::stats::frame_join::*

my sales = dataframe [opt_int_column "id" [just 3,nil,just 2],int_column "qty" [4,5,6]]
my names = dataframe [str_column "name" ["A","B","C","D"],opt_int_column "key" [just 3,just 3,just 1,nil]]
my rows = sales.join_full [0] [1] names
say: (rows.ints 0).options
say: (rows.strings 2).options
say: (sales.join_anti [0] [1] names).nrows
```

| メソッド | 関数 | 残す行 |
| --- | --- | --- |
| `a.join_inner js ks b` | `frame_inner_join js ks a b` | 一致した組すべて |
| `a.join_left js ks b` | `frame_left_join js ks a b` | 一致した組と、相手のない左の行 |
| `a.join_full js ks b` | `frame_full_join js ks a b` | さらに相手のない右の行を末尾に追加 |
| `a.join_semi js ks b` | `frame_semi_join js ks a b` | 相手のある左の行だけ。各行は 1 回 |
| `a.join_anti js ks b` | `frame_anti_join js ks a b` | 相手のない左の行だけ。各行は 1 回 |

左の行順、次に右の行順を保つ。左右の同じキーがそれぞれ 2 行、3 行なら一致は 6 行になる。
最初の 3 種類では左の列の後ろに右のキー以外の列を並べる。右にしかない行でもキーは左の列名で残る。
出力で同名になる列は先に `rename_column` で改名する。最後の 2 種類は左の列だけを返し、一致した組の列挙を省く。

## 回帰と予測　`std::stats::frame_model`

`FrameModels` の `d.model_sample y xs labels`、または `frame_sample y xs labels d` を使う。
応答 `y` と数値変数 `xs` は整数列または浮動小数点列、カテゴリ変数 `labels` は文字列列の位置で指定する。
使う列を重複させず、変数のない種類には `[]` を渡す。数値はモデルの入力で浮動小数点数に変換する。
大きな整数もキーとしては正確に比較できるが、説明変数に使う場合は丸めが起こりうる。

```yulang
use std::stats::dataframe::*
use std::stats::frame_model::*
use std::stats::model::*
use std::stats::prediction::*

my d = delimited_frame "," [float_type,int_type,str_type] "y,x,site\n3,0,A\n1,0,B\n5,1,A\n3,1,B\n7,2,A\n5,2,B\nNA,4,C"
my s = d.model_sample 0 [1] [2]
my model = as_predictor: s.fit lm
my future = delimited_frame "," [str_type,int_type] "site,x\nA,4\nB,NA\nB,1"
my result = future.with_column: future.prediction_column "prediction" model s.design
say: s.indices
say: (result.floats 2).options
```

予測は丸めを除いて `[just 11.0, nil, just 3.0]`。学習に使ったのは行 0 から 5 まで。
応答が欠損した最後の行にしかない C は学習した水準に含めない。

- 選んだ列がすべて観測された行から [`model_sample`](model_data.md) を作る。
  `s.indices` は元の行番号。既存の `s.fit`、`s.interact`、`s.aligned` が使える。
  既定の対比は最初の水準を基準にする。`d.model_contrasts coding y xs labels` または
  `frame_contrasts coding y xs labels d` では、元の列番号と水準数から対比行列を返す関数を指定する。
- `future.design_for s.design` または `frame_design_rows s.design future` は、学習時の列名で入力を探し、
  水準・対比・交互作用を再利用して `indices` と `rows` を返す。応答列は不要。
  必須列がない場合や、予測対象の行に未知の水準がある場合は中止する。
- `future.predict_using model s.design` または `frame_predictions model s.design future` は
  予測できた行の `indices` と `values` を返す。
  `future.prediction_column name model s.design` または `frame_prediction_column name model s.design future`
  は、入力に欠損があった行に欠損を戻し、元の行数の `frame_column` にする。

## 縦持ちと横持ちを変換する　`std::stats::frame_reshape`

`FrameReshape` の `longer` と `wider` では、識別子を複数列にできる。欠損と実測値の 0 を保つ。

```yulang
use std::stats::dataframe::*
use std::stats::frame_reshape::*

my d = dataframe [int_column "id" [1,2],opt_int_column "apr" [just 0,nil],int_column "may" [6,8]]
my long = d.longer [0] "month" "count"
my wide = long.wider [0] 1 2
say: (long.strings 1).required
say: (long.ints 2).options
say: (wide.ints 1).options
```

- `frame_pivot_longer ids key value d` は識別子 `ids` を指定順に残し、それ以外を同じ型の測定列として縦に積む。
  出力の末尾は、元の列名を入れる文字列列 `key` と測定列 `value` になる。元の 1 行ごとに測定列を左から並べる。
  型が混在する場合は、先に `select_columns_at` で同じ型の列を選ぶ。
- `frame_pivot_wider ids key value d` は列番号で指定する。識別子の組と見出しを初出順に並べ、
  見出しには `key` 列の空でない文字列を使う。見出しの欠損や識別子列名との衝突はエラーになる。
  入力が 0 行なら見出しを得られないため、識別子列だけが残る。
  対応する値がなければ欠損。識別子と見出しの組が重複すると、最初の測定値が欠損でも中止する。

## 件数・試行数・観測時間・分類ラベル　`std::stats::frame_responses`

`FrameResponses` は [件数とラベルのモデル](responses.md) の標本を作る。
`xs` が数値の説明変数、`gs` がカテゴリの説明変数。応答・分母・説明変数がそろった行だけを使い、
その行からカテゴリの水準を学習する。件数、試行数、観測時間については、ほかの列が欠損している行でも観測値を検査する。

| メソッド | 関数 | 応答と分母 |
| --- | --- | --- |
| `d.count_sample y xs gs` | `frame_count_sample y xs gs d` | 件数は 0 以上 2⁵³ 以下の整数列 |
| `d.exposure_sample y time xs gs` | `frame_exposure_sample y time xs gs d` | 件数と正の観測時間の数値列 |
| `d.trial_sample hits n xs gs` | `frame_trial_sample hits n xs gs d` | 成功数と正の試行数。どちらも件数の範囲内で、成功数が試行数以下 |
| `d.label_sample y xs gs` | `frame_label_sample y xs gs d` | 学習に使う行で 2 水準以上ある文字列列 |

`frame_count_contrasts`、`frame_exposure_contrasts`、`frame_trial_contrasts`、`frame_label_contrasts` は、
それぞれ上の関数の先頭に対比を作る関数を追加して呼ぶ。

```yulang
use std::stats::dataframe::*
use std::stats::frame_model::*
use std::stats::frame_responses::*
use std::stats::glm::*

my t = delimited_frame "," [int_type,float_type,int_type] "hits,x,trials\n1,0,2\n1,1,3\nNA,2,6\n3,1,4\n5,0,NA"
my s = t.trial_sample 0 2 [1] []
my model = s.fit (binomial_glm 60)
my test = dataframe [int_column "x" [0,1]]
say: s.indices
say: (test.predict_using model s.design).values
```

試行数を使ったこの例では、0 と 1 に対する推定成功確率はそれぞれ 1/2 と 4/7 になる。
件数と試行数のモデルには `predict_using` が使える。観測時間と分類ラベルを使う場合は、学習時の標本 `s` を渡す。

- `test.exposures_for s` と `frame_exposure_rows s test` は、新しい表の観測時間、行番号、設計行列を返す。
  `test.predict_with_exposure m s` と `frame_exposure_predictions m s test` は、新しい観測時間に対する予測件数を返す。
- `test.predict_labels m s` と `frame_label_predictions m s test` は行番号、ラベル ID、ラベルを返す。
  `test.predict_probabilities m s` と `frame_label_probabilities m s test` では、確率の列順を `levels` で確認できる。
  `s.fit_in` で指定した順序を反映する。
