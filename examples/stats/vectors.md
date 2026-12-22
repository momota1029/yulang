# 多変量分布と判別分析

[分析の手順に戻る](README.md) ・ [分布の実行例](vectors.yu) ・ [判別分析の実行例](discriminant.yu)

## 多変量正規分布と多変量 t 分布　`std::stats::vectors`

`multivariate_normal mu covariance` と `multivariate_t df mu shape` は
同じ型 `elliptical_law` の値を返す。`location` は位置、`shape` は尺度行列。
分布を作るときに行列を Cholesky 分解し、各行の密度や乱数の計算で再利用する。
行列は対称正定値とする。`df` は t 分布の自由度で正の実数。正規分布は内部で 0 を使う。

```yulang
use std::stats::vectors::*
use std::stats::methods::*

my t = multivariate_t 5 [1,2] [[4,2],[2,10]]
say (t.dimension, t.vector_mean, t.vector_covariance)
say: t.logpdf [3,6]
say: t.densities [[1,2],[3,6],[4,9]]
my batch = t.draw 27 3
say: t.log_likelihood batch.values
```

- `d.vector_mean` と `d.vector_covariance` は平均ベクトルと共分散。正規分布では位置と
  尺度行列に等しい。t 分布は自由度が 1 を超えるときに平均が定まり、2 を超えるときに
  共分散が `df/(df-2)` 倍の尺度行列となる。存在しないモーメントを求めると停止する。
- `d.pdf x` と `d.logpdf x` は 1 行の密度と自然対数密度。`d.draw seed n` は
  `sample_vectors seed n d` に対応し、`values` に n 行と `seed` に次の状態を返す。
  密度の関数形式は `dmvnorm mu covariance x` と `dmvt df mu shape x`、
  乱数は `rmvnorm seed n mu covariance` と `rmvt seed n df mu shape`。
- `rows.fit_gaussian` で分母 `n` の共分散を使い正規分布を推定する。
  列が多い場合には [縮小推定](covariance.md) の結果に `.gaussian_from` を適用する。
  例として `rows.ledoit_wolf.gaussian_from` がある。

### 周辺分布・条件付き分布・線形変換

```yulang
use std::stats::vectors::*

my d = multivariate_normal [1,2] [[4,2],[2,10]]
my second = d.marginal [1]
my given = d.conditional [0] [5]
my difference = d.affine [[1,-1]] [0]
say (second.location, second.shape)
say (given.location, given.shape)
say (difference.location, difference.shape)
```

| メソッド | 関数 | 返す分布 |
| --- | --- | --- |
| `d.marginal ids` | `marginal_law ids d` | 0 始まりの成分番号を指定順で抜き出す |
| `d.conditional ids values` | `conditional_law ids values d` | 指定成分を与えたときの残りの成分を元の順で返す |
| `d.affine a b` | `affine_law a b d` | 行列 A とベクトル b に対する AX+b |

成分番号は 1 個以上、重複なし。条件付けには未観測成分も必要となる。
上の例では第 2 成分の分散は 10、第 1 成分が 5 のときの条件付き分散は 9。
t 分布では自由度が観測成分数だけ増え、条件付き尺度にも観測値が反映される。
線形変換後の尺度が特異な場合は停止する。

### `VectorLaw` を実装する

`VectorLaw` の `log_density` は 1 行を対数密度に変換する。
`VectorDensities` を開くと、`densities law rows` と `log_densities law rows` を
`law.densities rows` と `law.log_densities rows` でも呼べる。
`log_likelihood law rows` は独立な行の対数密度の和。密度 0 の対数には負の無限大を使える。
関数だけを持っている場合は `vector_model f` で `vector_density` に包むこともできる。

```yulang
use std::stats::methods::*
use std::stats::vectors::*

struct independent_normals {log_constant:float} with:
    impl VectorLaw:
        pub d.log_density row = d.log_constant-0.5*(row[0]*row[0]+row[1]*row[1])

my law = independent_normals {log_constant: -1.8378770664093455}
my rows = [[0,0],[1,2]]
say: law.densities rows
say: log_likelihood law rows
```

## 線形・二次判別分析　`std::stats::discriminant`

```yulang
use std::stats::methods::*

my x = [[-1],[0],[1],[-2],[0],[2]]
my y = ["narrow","narrow","narrow","wide","wide","wide"]
my linear = x.lda y
my quadratic = x.qda y
say quadratic.class_levels
say: linear.predict_proba [[0]]
say: quadratic.predict_proba [[0]]
say: (quadratic.with_priors [1,4]).predict [[0],[4]]
```

線形判別分析（LDA）は全クラスで群内共分散を共有し、二次判別分析（QDA）はクラスごとに
共分散を推定する。上の例では平均が共通で、0 における先頭クラスの事後確率は
LDA で 1/2、QDA で 2/3 となる。

| 関数 | 共分散の分母 |
| --- | --- |
| `lda rows labels`、`qda rows labels` | R の `MASS` の `method="moment"` に合わせ、全件数からクラス数を引いた値、またはクラス件数から 1 を引いた値 |
| `lda_mle rows labels`、`qda_mle rows labels` | 全件数またはクラス件数。R の `method="mle"` と scikit-learn 1.9 以降の既定の SVD 解法に対応 |
| `shrinkage_lda w rows labels`、`shrinkage_qda w rows labels` | `lda`、`qda` と同じ分母から推定した行列を `shrunk_covariance` で縮小。`w` は 0 以上 1 以下 |

`discriminant_model` は [Classifier](classification.md) を実装する。
`predict` はラベル、`predict_proba` は初出順のクラスごとの事後確率、`score` は正解率。
`model.predict_log_proba rows` は `discriminant_log_proba model rows` と同じ対数確率を返す。
既定の事前確率は訓練ラベルの構成比。`model.with_priors weights` または
`discriminant_priors weights model` で、同じクラス順に正の重みを与えて変更できる。
QDA では各クラス 2 件以上を必要とする。使う共分散が特異な場合は停止する。
