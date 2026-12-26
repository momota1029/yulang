# 似た観測を近くに置く自己組織化マップ

`std::bioc::som` は、各区画に観測と同じ列数の数値ベクトル（コード）を置く。
区画には 0 から番号を付け、各行を最も近いコードの区画に割り当てる。
[自転車の貸し出しと返却の図](../yumark_statistics/README.md#自転車が集まるのは朝か夕方か)も参照。

## 一度に全体を更新する

`SelfOrganizingMaps` の `batch_som` は各回の初めにコードを固定して所属を決める。
次に、各区画で自分と近隣に入った観測を平均して新しいコードにする。
ここでは横 4 区画、半径 1 で 1 回更新する。
左端の区画は値 1、2 と、右隣の 9 を平均して 4 になる。

```yulang
use std::bioc::som::*

my x = [[1.0],[2.0],[9.0],[22.0],[26.0],[30.0]]
my init = [[0.0],[8.0],[21.0],[31.0]]
my grid = rectangular_grid 4 1
my f = x.batch_som grid [1.0] init
say f.labels
say f.som_counts
say: f.som_plane 0
say f.som_u_matrix
say f.topographic_error
my next_day = [[4.0],[11.0],[30.0]].project_som f
say next_day.labels
```

```text
[0, 0, 1, 2, 3, 3]
[[2, 1, 1, 2]]
[[4.0, 12.0, 21.75, 26.0]]
[[8.0, 17.75, 14.0, 4.25]]
just 0.0
[0, 1, 3]
```

`som_fit` の `codes` は最終コード、`labels` は各観測の区画、`sizes` は区画ごとの件数、
`squared_distances` は各観測から割り当てたコードまでの距離の二乗である。
同点では区画番号の小さい方を選ぶ。`project_som` は同じコードに新しい表を載せ、
件数、各行の区画と誤差を計算し直す。列の並びと尺度は学習時に合わせる。

## 格子と近傍

`som_grid` は `rectangular_grid 列数 行数` または `hexagonal_grid 列数 行数` で作る。
左下の行から横へ進み、次の行は一つ上に置く。
`g.som_positions` は格子上の座標、`g.som_distance i j` は 2 区画の距離、
`g.som_distances` は全区画間の距離の正方行列である。

- 長方形は横と縦の差の大きい方を使う。斜め隣の区画も距離 1 になる。
- 六角格子では、行の間隔を `√3/2` にし、0 始まりで偶数行を右に半単位ずらして
  ユークリッド距離を使う。中央の区画には距離 1 の隣が六つある。
- `g.toroidal_grid` は左右と上下をつなぎ、短い方の距離を使う。
  六角格子で行数が奇数のときは上下の継ぎ目で横のずれがなく、距離が 1 未満になる対もある。

## 更新方法を選ぶ

`radii` には各回の非負の半径を順に並べる。`som_schedule 4 1.5 0.0` は
`[1.5,1.0,0.5,0.0]` を作る。`initial` には区画順に初期コードを 1 行ずつ与える。
学習中の各回は入力表を 1 回読み、最後に所属と誤差を求めるためにもう 1 回読む。

| 操作 | 学習方法 |
| --- | --- |
| `x.batch_som g radii initial` | 半径以内の観測を等しく重み付けして一括更新 |
| `x.batch_som_by weight g radii initial` | 半径と格子上の距離から近傍の重みを計算して一括更新 |
| `x.online_som g radii rates initial` | 各回の学習率を `rates` で指定し、先頭から 1 行ずつ更新 |
| `x.online_som_by weight g radii rates initial` | 各行へ近づける割合を学習率と近傍の重みの積で決める |
| `x.seeded_som seed g radii` | 重複なしの行抽出で初期化し、一括更新。`indices`、次の `seed` と `fit` を返す |

既定の `som_bubble` は半径以内が 1、外側が 0 になる。
`som_gaussian` は距離 `d`、半径 `r` に対し `exp(−d²/(2r²))` を使う。
どちらも半径 0 なら自分だけを更新する。学習率、重みとも 0 以上 1 以下の有限値を使う。
寄与がない区画のコードはそのまま残す。オンライン版は行を無作為に並べ替えない。

## 地図を読む

- `f.som_counts` は観測数、`f.som_plane j` は第 `j` 列のコード、`f.som_u_matrix` は
  格子上で距離 1 以内にある別の区画とのコード間の距離の合計を格子の形で返す。
  合計は周囲の区画数にも依存する。空の区画にもコードがある。
- `quantization_error` は、各行から最も近いコードまでのユークリッド距離の平均。
  `topographic_error` は近い順に二つ選んだ区画が格子上で距離 1 を超える観測の割合である。
  1 区画しかなければ `nil`、それ以外では `just` に包む。
- `std::mark::clusters` の `f.som_overview` は観測数と隣接区画までの距離の合計を
  別々の尺度で示す。`f.som_components i j fields` は列名を付け、二つの列を共通の色で比べる。
  `f.som_components_at limit i j fields` では色の範囲を上下 `limit` に固定できる。
  [原稿](../yumark_statistics/som.yu)では朝と夕方の増減を比べた。

[bluster の SomParam](https://bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf)
が利用する [kohonen](https://cran.r-project.org/web/packages/kohonen/kohonen.pdf) と
[一括更新の数値を比較する](../../tools/bioc/compare_som.py)。
入力は有限の数値表一つとし、R の複数レイヤーの重み付けや乱数による同点の解消は含めない。
