# 何群にするかを決めずに代表点を探す

`std::bioc::affinity` のアフィニティ伝播は、各行が別の行をどの程度代表できるかを
類似度で表す。似た行の集まりから代表点を選ぶ。`k` を与える
[PAM](../stats/medoids.md)とは異なり、代表になりやすさを表す「選好度」を指定する。

`x.affinity_propagation` は、行を観測とする座標表から、点どうしの距離の二乗に
負号を付けた類似度を求める。選好度には対角を除く類似度の中央値を使う。
`x.affinity_quantile q` で分位点、`x.affinity_at p` で共通の選好度を直接指定できる。
選好度を高めると、より多くの点が代表になる傾向がある。

## 類似度を一度計算して使い回す

次の例では 7 点の類似度から選好度を求め、減衰率を 0.75、同じ候補集合が続く回数を 12、
反復上限を 220 として計算する。各操作は `AffinityClustering` のメソッドでも使える。

```yulang
use std::bioc::affinity::*

my x = [[0.0],[1.0],[2.0],[4.0],[6.0],[8.0],[17.0]]
my s = x.affinity_similarities
my p = s.affinity_preference 0.5
my prefs = (0..<7).map: \_ -> p
my a = s.affinity_with 0.75 12 220 prefs
say (p,a.converged,a.iterations)
case a.fit:
    nil -> say "no exemplars"
    just f ->
        say (f.exemplars,f.sizes)
        say (f.labels,f.representatives)
        say (f.data_score,f.preference_score,f.net_similarity)
```

```text
(-25.0, true, 21)
([1, 4, 6], [3, 3, 1])
([0, 0, 0, 1, 1, 1, 2], [1, 1, 1, 4, 4, 4, 6])
(-10.0, -75.0, -85.0)
```

- `x.affinity_similarities` は座標を 1 回読み、対角が 0 の正方行列を作る。
  `s.affinity_preference q` はこの表の対角を除いた `n(n−1)` 個から分位点を求める。
  1 点だけなら 0 とする。
- `s.affinity_from prefs` は有限の類似度行列を受け取る。行 `i` を列 `j` で代表する
  類似度が `s[i][j]` で、対角は点ごとの選好度 `prefs` で置き換える。
  減衰率 0.9、連続 100 回、上限 1,000 回が既定値である。
- `s.affinity_with damping stable limit prefs` でこの三つを指定する。
  減衰率は 0.5 以上 1 未満、連続回数と上限は正の整数を使う。
  類似度が非対称でも使える。反復ごとの時間と作業領域はともに行数の二乗に比例する。

## どこまで代表が定まったか

戻り値 `affinity_result` の `converged` は、空でない同一の候補集合が指定回数続いたかを示す。
`iterations` は反復回数、`preferences` は各点の選好度、`evidence` は候補になる根拠を表す
二つのメッセージの対角成分の和。これが正の行を候補 `candidates` にする。
1 点だけなら反復 0 回でその点を採用する。

`fit` が `just f` のとき、`f` は `exemplar_partition` である。
最初の群ごとに類似度の合計が最大となる行を代表に選び直し、全行を再度割り当てる。
同点では元の行番号の小さい方を選び、代表点自身は自分の群に入る。

| 項目 | 読み方 |
| --- | --- |
| `exemplars`、`sizes` | 代表の元の行番号を昇順で並べた列と、各群の件数 |
| `labels`、`representatives` | 各行の群番号と、その群を代表する元の行番号。添字はすべて 0 始まり |
| `data_score` | 代表以外の各点について、割り当てられた代表との類似度を足した値 |
| `preference_score`、`net_similarity` | 代表の選好度の合計と、それに `data_score` を加えた得点 |

次はあえて上限を短くした例である。反復時の候補と、群内で選び直した代表を区別できる。

```yulang
use std::bioc::affinity::*

my x = [[0.0],[1.0],[2.0],[4.0],[6.0]]
my s = x.affinity_similarities
my p = [-1.0,-1.0,-1.0,-1.0,-1.0]
my r = s.affinity_with 0.75 10 8 p
say (r.converged,r.iterations,r.candidates)
case r.fit:
    nil -> say "none"
    just f -> say (f.exemplars,f.labels,f.net_similarity)
```

```text
(false, 8, [3, 4])
([2, 4], [0, 0, 0, 0, 1], -11.0)
```

`converged` が `false` の間は結果を暫定値として扱う。代表候補が一つもないときは
`fit` が `nil` になる。対称性を崩すための乱数は加えない。全行が同じで既定の選好度を使うなど、
初回のすべてのメッセージが 0 なら、その場で停止する。

[bluster の AffinityParam](https://bioconductor.org/packages/release/bioc/manuals/bluster/man/bluster.pdf)
が利用する [apcluster](https://cran.r-project.org/web/packages/apcluster/apcluster.pdf) と
[同じ入力で比較する検査](../../tools/bioc/compare_affinity.py)では `nonoise=TRUE` を指定した。
