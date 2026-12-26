# CSV と TSV を読みながら主成分を求める

[入力 CSV](files/readings.csv) の 4 観測から 1 成分を学習し、
[次の TSV](files/next.tsv) の 3 観測に当てる。[コード全体](files/pca.yu) は
リポジトリのルートで手元のファイルを読める CLI を使って実行する。

```sh
out=${CARGO_TARGET_DIR:-target}
"$out/release/yulang" run examples/bioc/files/pca.yu
```

ここでは **1 行が 1 観測、1 列が 1 変数**。地点名は文字列のまま除き、
`level` と `change` を学習に使う。次の表は列の順番が違う。
`fit` は学習時の変数名を使って並べ直し、学習時の平均を引いてから得点を求める。

```yu
use std::bioc::files::*
use std::bioc::file_pca::*

my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my training = csv_matrix(columns=just [1,2],path "examples/bioc/files/readings.csv")
my fit = fit_file_pca(rank=just 1,block_size=2,training)
my next_file = tsv_matrix(path "examples/bioc/files/next.tsv")
my result = fit.fold_score_blocks 2 0 (\n i scores -> n+builtin::length scores) next_file
say: (fit.variance,result.names,result.state)
```

この例の第 1 成分は `change` の軸で寄与率は 80%。ブロックの先頭位置は 0 と 2、
得点は丸めると 5、−1、2 になる。上の式で保持する集計値は件数の 3 だけ。

## Playground で分割読み出しを試す

次の例では、`read_chunk` に対する応答を Yulang の `catch` で用意する。
`body` は短い CSV のデータ。読み出し開始位置が 0 のときだけ全体を返し、
それ以降は末尾を伝える。小さな表で、学習時の分割幅 2 と得点計算時の分割幅 3 を試せる。

```yulang
use std::bioc::files::*
use std::bioc::file_pca::*

my body = "level,change\n9,0\n11,0\n10,-2\n10,2\n"
my total = (std::text::str::to_bytes body).len
my provide (x: [_] _) = catch x:
    std::io::file::file::read_chunk (path,start,size), k ->
        if total > size: builtin::abort "sample exceeds one chunk"
        if start == 0: provide: k (result::ok (body,total))
        else: provide: k (result::ok ("",start))
    v -> v

my input = csv_matrix(std::text::path::of_bytes: std::text::str::to_bytes "readings.csv")
my fit = provide: fit_file_pca(rank=just 1,block_size=2,input)
say: (fit.names,fit.variance)
my count a i rows = a+[(i,builtin::length rows)]
my scores = provide: fit.fold_score_blocks 3 [] count input
say: (scores.names,scores.state)
```

```text
([level, change], [80.0])
([PC1], [(0, 3), (3, 1)])
```

最後の行の組はそれぞれブロックの先頭位置と観測数。入力が 1 回の読み出し要求に収まる
この例に限り、端末のファイルを開かずに CLI と Playground の両方で実行できる。
大きなファイルや数値行の一時保存を使う例は CLI で実行する。

## 読みながら群の中心を求める

[ミニバッチ k-means](minibatch.md)では `fold_file_blocks` の初期値に
`minibatch_state` を渡せる。[CSV](files/readings.csv) の 2 列を 2 行ずつ読み、
中心とそこに割り当てた件数だけを引き継ぐ。学習後、同じ表を 3 行ずつ読み直す。
最初の出力はバッチ数と学習中の件数、次の 2 行は先頭行の位置と最終的な群番号、最後は全行数である。

[実行結果](files/minibatch.yu)

```text
(2, [3, 1])
(0, [0, 0, 0])
(3, [1])
4
```

## 読み出し

`std::bioc::files` の `csv_matrix` と `tsv_matrix` は
`std::text::path::path` から `matrix_file` を作る。読み出しは処理ごとに始まる。

| 操作 | 渡される値 |
| --- | --- |
| `fold_file_rows z f file`、`file.fold_file_rows z f` | `f 状態 行番号 数値行` |
| `fold_file_blocks b z f file`、`file.fold_file_blocks b z f` | `f 状態 先頭行番号 数値行の配列` |

- 位置はすべて 0 始まり。行番号は見出しと空行を除いた観測の順番。
  正の `b` を渡す。最後は `b` 行より短いことがあり、空のブロックは渡さない。
- 戻り値の `rows` は観測数、`cols` と `names` は渡した列の数と名前、`state` は最後の状態。
  見出しだけなら 0 行で初期値を返す。列の決まらない空ファイルはエラー。
- 既定は先頭行に見出しがある全列。見出しは空欄や重複を避ける。
  `columns=just [2,1]` のように、元の列位置で選択と並べ替えができる。
  行名用に先頭の見出しが空欄ならその列を選択から外す。
  `header=false` では第 1 行もデータとし、元の列番号の十進表記を名前とする。
- 区切り、二重引用符、引用符内の改行は `std::stats::table` の規則に従う。
  UTF-8 の先頭の BOM は読み飛ばす。選んだ値はすべて有限の数値が必要。
  空欄、`NA` などの非数値や列数の違う行はエラー。

### 観測がなければ `nil` を返す

初期値には数値、空リスト `[]`、組のほか、`opt` も使える。次の例は
`level` が最大の行番号と値だけを保つ。同じ最大値なら最初の行を残す。
見出しだけの入力では `next` が呼ばれず、結果は `nil` になる。

```yu
use std::bioc::files::*

my highest file =
    my next state i row = case state:
        nil -> just (i,row[0])
        just (_,x) -> if x < row[0]: just (i,row[0]) else: state
    my scan f = f.fold_file_rows nil next
    (scan file).state

my path = std::text::path::of_bytes: std::text::str::to_bytes "examples/bioc/files/readings.csv"
say: highest (csv_matrix(columns=just [1],path))
```

```text
just (1, 11.0)
```

## 欠損位置を保って集計する

[測定値の表](files/gaps.csv)の空欄と `NA` は未観測で、0 は観測値である。
`std::bioc::masked_files` の `MaskedFileRows` を開くと、同じ `csv_matrix`、
`tsv_matrix` に対して以下の読み方を選べる。行や列は 0 始まり。

| メソッド | 内容 |
| --- | --- |
| `file.read_masked_matrix` | 選んだ列を読み込み、行番号を文字列の ID にする |
| `file.read_masked_features key` | 第 key 列を一意で空でない行 ID に使い、残りの選択列を読み込む |
| `file.fold_masked_rows z f` | 1 行ずつ `f state i row` を呼ぶ |
| `file.fold_masked_feature_rows key z f` | 1 行ずつ `f state i id row` を呼ぶ |
| `file.fold_masked_blocks size z f` | 最大 size 行ずつ `f state first matrix` を呼ぶ |
| `file.fold_masked_feature_blocks key size z f` | 最大 size 行ずつ `f state first ids matrix` を呼ぶ |

最初の 2 つは全行を保持する `masked_table` を返す。`row_ids`、`col_ids`、`matrix` を
持ち、ヘッダーだけの表でも列数は残る。後の 4 つは `fold_file_rows` と同じく
`rows`、`cols`、`names`、`state` を返す。ストリーム処理で受け取る ID は元の値であり、
ファイル全体での一意性は調べない。ID 列を数値列に重ねて指定することはできない。

1 行の `masked_row` には `values` と `present` の 2 本の配列がある。
`std::stats::missing` の `observed` に渡すと観測値だけを取り出せる。
ブロックは[欠損位置を持つ行列](missing.md)で、`first` は先頭行のファイル中の位置。
次の例は各ブロックから観測数と平均だけを取り出す。全欠損の行も ID と一緒に残る。

```yu
use std::bioc::files::*
use std::bioc::masked_files::*
use std::bioc::missing::*

my path = std::text::path::of_bytes: std::text::str::to_bytes "examples/bioc/files/gaps.csv"
my file = csv_matrix(path)
my emit state first ids m =
    my means = m.row_mean_estimates
    say: (first,ids,m.row_nobs,means.values,means.present)
    state+(builtin::length ids)
my summary = file.fold_masked_feature_blocks 0 2 0 emit
say: (summary.names,summary.state)
```

```text
(0, [North, West], [2, 1], [2.0, 0.0], [true, true])
(2, [South, East], [0, 3], [0.0, 5.0], [false, true])
([x, y, z], 4)
```

通常の読み出しは欠損を許さない。どちらを選んでも、数値として読めない選択列や
幅の異なる行はエラーになる。分解や予測には、[補完または部分選択](missing.md)で
入力を確定した後の数値を使う。

### 欠損のある地点を主成分得点で照合する

[実行例](files/nearest_sites.yu)は [基準の CSV](files/gaps.csv) で全項目が欠けた
South を除き、残りの地点から列平均と主成分を求める。
[新しい地点の TSV](files/new_sites.tsv) では、列名を基準表の順に合わせ、
基準表の平均で欠損を補う。新しい地点は平均や主成分の学習に含めない。
第 1、第 2 主成分の平面で、[一番近い基準地点までの距離](neighbors.md)を求める。

```sh
out=${CARGO_TARGET_DIR:-target}
"$out/release/yulang" run examples/bioc/files/nearest_sites.yu
```

| 地点 | 観測できた項目数 | 距離（小数第 3 位まで） |
| --- | ---: | ---: |
| Coast | 2 | 0.000 |
| Plain | 2 | 2.357 |
| Hill | 0 | 空欄 |
| Bay | 3 | 1.803 |

出力は先頭列を地点 ID とする CSV。Hill は基準表にない `other` にだけ値を持つ。
これを観測数に含めず、距離も計算しない。基準表にある列が予測用の表に一つでも
なければ停止する。学習用の各列に少なくとも一つの観測値が必要である。
入力の表をメモリに読み込む例で、`--` の後に別の CSV と TSV のパスを順に渡せる。
[HDF5 と交換する例](hdf5.md#距離が求まらない地点も保存する)も参照。

## 分解と予測

`std::bioc::file_pca` の `FileDecompositions` は既定の指定なら
`file.file_singular_values` と `file.fit_file_pca` で呼び出せる。

| 関数 | 既定の処理 |
| --- | --- |
| `file_singular_values(file)` | 元の行列の特異値を大きい順に返す |
| `fit_file_pca(file)` | 列の中心を引いて、2 行以上のデータから `file_pca_model` を作る |
| `predict_file_pca fit m`、`fit.predict_rows m` | [MatrixSource](sources.md) の列を学習時と同じ順に渡し、全得点を受け取る |
| `fold_score_blocks b z f file fit`、`fit.fold_score_blocks b z f file` | 列名で合わせ、`f 状態 先頭行番号 得点行の配列` で集計する |

`center` は列ごとの中心化、`scale=true` は処理後の各列を二乗和の
`n−1` 分の 1 の平方根で割る指定。尺度が 0 の列は標準化できない。
`rank=just k` は先頭 `k` 成分を返す。省略時は行数と列数の小さい方まで。
`block_size` の既定値は 64。得点計算のブロック幅は学習時と変えてよい。

モデルには学習時の観測数 `rows`、列名 `names`、列変換 `transform`、
負荷量 `rotation`（変数 × 成分）、標準偏差 `sdev`、全成分を分母にした
寄与率 `variance`（%）が入る。学習データの得点も `fold_score_blocks` で取り出す。
予測用ファイルの余分な列は無視し、必要な名前がなければエラー。
集計結果の `names` は `PC1` から順に並び、`cols` は成分数になる。

## 読み出す回数と大きさ

学習時にファイルを 2 回読む。1 回目に観測数 `n`、選んだ変数の数 `p` と各列の値の範囲を調べる。
2 回目の処理は表の向きで変わる。以下の `b` は `block_size` である。

| 表の形 | QR 分解に渡すデータ | 保持する数値の個数 |
| --- | --- | --- |
| `n ≥ p` | 観測を最大 `b` 行ずつ読み、三角行列を更新する | `O(p² + bp)` |
| `n < p` | 選んだ列の `n` 行を配列に保持し、変数を最大 `b` 個ずつまとめて渡す | `O(np + n²)` |

縦長か正方形の表を中心化するときは、先頭に 1 の列を足して三角化し、切片に対応する行と列を取り除く。
横長の表では、各変数を中心化・標準化の指定に従って変換してから行と列を入れ替える。
例えば 9 観測・129 変数なら 9×9 の三角行列を分解し、変換した各変数を射影して負荷量を求める。
この場合、`b` を小さくしても 9 行分の配列は必要になる。
`rank` を小さくしても三角行列の幅は変わらない。

得点を得るには対象ファイルをもう一度読む。処理中のファイルは変更しないこと。
入力の最長レコードや利用者が集計状態に残すデータには別に領域が必要になる。
非ゼロが少なければ[疎行列](sparse.md)、少数の成分だけを近似したいときは[近似分解](randomized.md)も参照。

## 特徴量が行のファイル

[PCAtools](pcatools.md) の向きでは、1 行が 1 特徴量でサンプルが列に並ぶ。
[測定器の出力](files/channels.csv) をこの向きのまま読み、
[別の地点の TSV](files/held_out.tsv) を予測する[実行例](files/feature_pca.yu)。
同じ表から 3 成分を求めた [YuMark の原稿](../yumark_statistics/pcatools_files.yu)と
[図の見本](../yumark_statistics/pcatools_files.png)では、付け加えた地点の得点も表示する。
[PDF と HTML の作り方](../yumark_statistics/README.md#実行する)を参照。
予測結果を表にするには [得点の CSV 出力](files/score_csv.yu)と
[保存手順](exchange.md#ファイルに保存する)を使う。

```sh
out=${CARGO_TARGET_DIR:-target}
"$out/release/yulang" run examples/bioc/files/feature_pca.yu
```

```yu
use std::bioc::files::*
use std::bioc::pcatools::*
use std::bioc::pcatools_file::*

my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my f = csv_matrix(path "examples/bioc/files/channels.csv")
my fit = pca_feature_file(remove_var=just 0.2,rank=just 2,f)
say: (fit.xvars,fit.kept)
say: (fit.top_loadings 0 2).names
```

`reference` は一定のため、ばらつきが小さい方から 20% を除くと外れる。
残る 4 行は `offset`、`drift`、`change`、`level` の順で、元の位置は
`[4,3,2,1]`。第 1 成分の負荷量の絶対値が大きい 2 行は `offset` と `level`。

| 操作 | 結果 |
| --- | --- |
| `fold_feature_rows key z f file`、`file.fold_feature_rows key z f` | `f 状態 行番号 特徴量ID 数値行` で集計。戻り値の列名はサンプル名 |
| `pca_feature_file(file)`、`file.pca_feature_file` | [pca_result](pcatools.md) に選んだ特徴量と負荷量、サンプルの得点を格納 |
| `annotated_feature_pca(feature_data,metadata,file)` | 注釈表の第 0 列の ID で各表を入力に合わせてから特徴量を選ぶ |
| `project_feature_file(file,fit)`、`fit.project_feature_file file` | 学習時の ID で特徴量を探し、予測先のサンプル名 `yvars`、成分名 `components` と得点 `rotated` を返す |

`fold_feature_rows` は `std::bioc::files` から、他の 3 関数と
メソッドを提供する `FeatureFilePCA` は `std::bioc::pcatools_file` から読み込む。
`key` または名前付き引数 `id_column`（既定値 0）が特徴量 ID の元の列位置。
`columns` を省略すると、ID 列以外がすべてサンプルになる。
明示したときに ID 列を含めるとエラー。位置指定の前後とも見出しは一意にする。

学習には `center`、`scale`、`rank`、`remove_var`、`block_size` を指定でき、
[PCAtools 形式のメモリ上の入力](pcatools.md)と選択規則は共通。
注釈表には選択前のすべての ID が一つずつ必要。予測には残った特徴量が一つずつ必要で、
余分な特徴量の行も数値として読んだ後で計算から外す。ID は空欄と重複を許さない。

テキストは 1 回読み、`std::io::float_rows` に数値行を一時保存する。
長い行は `block_size`（既定値 64）以下の等幅の片に分け、最後の余りは読み出し時に除く。
ホストが大きな表を一時ファイルに退避するため、行数 × サンプル数 × 8 バイトと
端数を収める空き容量が必要になる。モデルは一時表を閉じた後も使える。

サンプル数 `n` が選択後の特徴量数 `p` 以下なら、特徴量を分割して `n × n` の
三角行列で分解する。`n > p` なら対応する片を特徴量ごとに読み、サンプルのブロックを
作って `p × p` の三角行列で計算する。どちらも全表をメモリに展開する必要はない。
小さい側の幅を `q`、ブロック幅を `b`、成分数を `k` とすると、
三角化と軸の回収で保持する数値は `O(q² + bq + (n+p)k)`。ほかに入力 1 行、
選択前のラベル・ばらつき、注釈や一時表のバッファが必要になる。
`b` を小さくすると一時表の読み出し回数は増える。
全得点を保持したくないときはサンプルを行に置き、`fit_file_pca` と
`fold_score_blocks` で必要な集計だけを残せる。

### 特徴量ファイルで先頭の数成分を近似する

`std::bioc::pcatools_file` には、[近似法](randomized.md)を選ぶ入口もある。
`random_feature_pca(k,file)` または `file.random_feature_pca k` を使う。
注釈を合わせる場合は `annotated_random_feature_pca(k,features,samples,file)`。
どちらも `pca_result` を返し、同じ `project_feature_file` を使える。

```yu
use std::bioc::files::*
use std::bioc::pcatools::*
use std::bioc::pcatools_file::*
my path s = std::text::path::of_bytes: std::text::str::to_bytes s
my f = csv_matrix(path "examples/bioc/files/channels.csv")
my m = random_feature_pca(remove_var=just 0.2,oversample=1,iterations=2,seed=42,2,f)
say m.variance
```

`k` は返す成分数。`oversample` の既定値は 5、`iterations` は 2、`seed` は 1。
`center`、`scale`、`remove_var`、`id_column` は通常法と共通。
候補の本数 `w = k + oversample` がサンプル数と選択後の特徴量数のどちらかに
届けば通常法を使う。そうでなければ数値行を一時表から 1 行ずつ読み、
候補の全方向に対する積を同じ走査で計算する。
射影に使う作業領域は `O((n+p)w + w²)`。反復を 1 回増やすと一時表の
選択行を 2 回多く読む。寄与率の分母は選択後の全成分に対応する二乗和。
近い特異値の順序や向きは変わり得る。精度が必要なら通常法でも比較する。
