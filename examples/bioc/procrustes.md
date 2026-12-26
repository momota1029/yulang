# 二つの配置を重ねる

同じ点を二度配置すると、軸の向きや全体の倍率が変わることがある。
`std::bioc::procrustes` の `Procrustes` では、同じ観測を同じ行に置き、
動かす側の表から基準の表へ合わせる。二つの表は行数も列数もそろえる。
点を位置で探し直す操作は含まない。
[同じ 18 点に別々の初期位置を与える例](../yumark_statistics/procrustes.yu)では、
二つの t-SNE の配置を[一枚に重ねて](maps.md#向きと大きさを合わせて一枚に重ねる)ずれを比べる。

## 四つの目印で合わせ、五つ目の点を調べる

`x.procrustes_at ids target` は指定した行だけで変換を決める。
`coordinates` と `residuals` には全点を元の順で返す。
軸を交換して全体を 2 倍にしたこの例では、最後の点だけが 5 ずれている。

```yulang
use std::bioc::procrustes::*
my x = [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[2.0,2]]
my target = [[10.0,18],[10.0,20],[12.0,18],[12.0,20],[19.0,22]]
my fit = x.procrustes_at [0,1,2,3] target
say fit
say fit.coordinates
say fit.residuals
say [fit.scale,fit.correlation,fit.disparity,fit.rmse]
say fit.rotation
say: fit.apply_procrustes [[3.0,2]]
```

```text
procrustes_fit(points=5, dimensions=2)
[[10.0, 18.0], [10.0, 20.0], [12.0, 18.0], [12.0, 20.0], [14.0, 22.0]]
[0.0, 0.0, 0.0, 0.0, 5.0]
[2.0, 1.0, 0.0, 0.0]
[[0.0, 1.0], [1.0, 0.0]]
[[14.0, 24.0]]
```

`procrustes_fit` の `reference` に元の基準位置、`rotation` に右から掛ける直交行列、
`scale` に非負の倍率が入る。`apply_procrustes` は別の行を同じ座標系に移す。
行ベクトルを x、両表の重心を a と b、直交行列を R、倍率を s とすると、
変換は `b + s (x − a) R`。`source` と `target` は各表の `map_frame` で、
重心を `midpoint + span × offset` の形で保持する。

| 書き方 | 当てはめる点と倍率 |
| --- | --- |
| `x.procrustes target` | 全点を同じ重みで使い、倍率も求める |
| `x.procrustes_at ids target` | 指定行だけを同じ重みで使う。行の重複は不可 |
| `x.weighted_procrustes w target` | 重み w を使う。0 なら当てはめから除外する |
| `x.rigid_procrustes target` | 全点を使い、倍率を 1 に固定する |
| `x.weighted_rigid_procrustes w target` | 重みを指定し、倍率を 1 に固定する |

どの計算でも鏡映を許す。重みは有限で非負、正の重みを付けた点が
両表でそれぞれ 2 か所以上に分かれることが必要。
直線上にしか目印がない場合などには、同じ誤差を与える向きが複数あり得る。
このとき目印の外側の予測は向きの選び方に依存する。

## 数値の意味

- `weights` は和を 1 にした重み。`residuals` は合わせた位置と基準の位置との
  行ごとのユークリッド距離。`rmse` はその二乗を重み付きで平均して平方根を取った値。
  重みが 0 の行も `residuals` には残る。
- `correlation` は両表から各重心を引き、それぞれの重み付き二乗和を 1 にして
  最適な向きに回したときの内積。`disparity` は `1 − correlation²`。
  この二つは両表の役割を交換しても変わらず、倍率を 1 に固定しても同じ定義を使う。
  座標の単位で残った誤差を読むには `rmse` を使う。
- `procrustes_correlation` だけなら、二つの表を重ねた座標は作らない。

## 行の対応を変えて似方を調べる

`procrustes_permutations` は動かす表の行を並べ替える。各行に 0 から n−1 までの
番号を一つずつ含める。`procrustes_test` は種と回数を受け取り、無作為に並べ替える。
いずれも全点を同じ重みで使う。対応が無関係という仮定の下で行を交換できる場合に使う。
並べ替えに制約がある場合は、許された順序を自分で渡す。

```yulang
use std::bioc::procrustes::*
my x = [[0.0,0],[1.0,0],[0.0,1],[1.0,1],[2.0,2]]
my target = [[10.0,18],[10.0,20],[12.0,18],[12.0,20],[19.0,22]]
my orders = [[0,1,2,3,4],[0,2,1,3,4],[3,0,1,2,4],[4,3,2,1,0]]
my test = x.procrustes_permutations orders target
say [test.extreme,builtin::length test.permutations]
say: test.p_value == 0.6
my random = x.procrustes_test 17 8 target
say random.extreme
say random.seed
say: x.procrustes_correlation target > 0.94
```

```text
[2, 4]
true
0
just 452598075
true
```

`procrustes_result` の `correlation` は元の対応での値、`permutations` は
並べ替えた後の各回の値。`extreme` は元の値以上の回数で、
差が `sqrt(2^-52)` 以内の同点を含める。`p_value` は `(extreme + 1) / (回数 + 1)`。
手で順序を指定した場合にも 1 を加える。上の 4 通りは計算の確認用に選んだ。
`seed` は乱数を使ったときだけ次の状態が入る。同じ順序の中で続きから再開できる。

式と照合先は [vegan の procrustes と protest](https://vegandevs.github.io/vegan/reference/procrustes.html)、
[SciPy の procrustes](https://docs.scipy.org/doc/scipy/reference/generated/scipy.spatial.procrustes.html)、
[orthogonal_procrustes](https://docs.scipy.org/doc/scipy/reference/generated/scipy.linalg.orthogonal_procrustes.html)。
乱数列は Yulang の `sample_indices` に従う。
