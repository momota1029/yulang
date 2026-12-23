# 同じ値が続く列を圧縮して扱う

[S4Vectors の Rle](https://bioconductor.org/packages/release/bioc/html/S4Vectors.html)
に対応する列は、隣り合う同じ値を一つの区間にまとめる。
区間ごとの値 `values`、長さ `lengths`、終端の一つ先 `ends` を配列で持つ。
`size` は展開したときの要素数である。開始位置は 0 から数える。

| 値 | 圧縮後の型 | 元の列から作る | 値と反復数から作る |
| --- | --- | --- | --- |
| 整数 | `integer_rle` | `rle xs` | `runs xs ns` |
| 有限な小数 | `numeric_rle` | `rle_numeric xs` | `numeric_runs xs ns` |
| 真偽値 | `logical_rle` | `rle_logical xs` | `logical_runs xs ns` |
| 文字列 | `label_rle` | `rle_labels xs` | `label_runs xs ns` |

長さは非負の整数で、長さ 0 の区間を除いてから同じ値をまとめる。
同じ区間の `0.0` と `-0.0` は等しい値として扱い、先頭の値を残す。
欠損のある測定では、観測できた位置を別の真偽値列に持つ。

## 別々の区切りを持つ列で絞り込む

次の例では 7 回の測定から 4 回を残す。間の区間を除くと同じ値が隣り合うため、
測定値も地点名も一つの区間に戻る。

```yulang
use std::bioc::vectors::*

my levels = numeric_runs [1.5,3.0,1.5] [3,2,2]
my sites = label_runs ["北","南","北"] [2,3,2]
my valid = rle_logical [true,true,false,false,false,true,true]
my kept = levels.keep_runs valid
say valid.sum_runs
say kept.values
say kept.lengths
say kept.mean_runs
say: (sites.keep_runs valid).values
say: sites.take_run_values [5,3,1,3]
say: (levels.window_runs 1 4).decode_runs
```

```text
4
[1.5]
[4]
1.5
[北]
[北, 南, 北, 南]
[1.5, 1.5, 3.0, 3.0]
```

`RunColumns` のメソッドと同じ計算を `keep_runs valid levels` のように関数でも呼べる。
`run_id i` は i 番目の位置を含む区間の番号、`run_at i` は値を返す。
`take_run_values` は指定した順と重複を保つ。位置は終端の配列を二分探索して求める。
`window_runs start width` では指定した範囲と重なる部分だけを圧縮したまま取り出す。
全体を展開する `decode_runs` は出力の大きさに注意する。

## 集計と独自の処理

`sum_runs` は整数・小数では総和、真偽値では真の個数を返す。
`numeric_rle` には平均 `mean_runs`、標本分散 `variance_runs`、
標本標準偏差 `sd_runs`、中央値 `median_runs` と、定数倍する前の
中央絶対偏差 `mad_runs` がある。反復数は整数のまま扱う。
平均・中央値・中央絶対偏差には少なくとも 1 要素、標本分散と標準偏差には 2 要素が必要である。

`fold_runs` は集計結果、値、長さを渡す。`fold_run_pairs` は 2 列のうち
いずれかの値が切り替わる位置まで進み、集計結果、左の値、右の値、共通部分の長さを渡す。
`keep_runs` と `fold_run_pairs` では展開後の長さが一致する必要がある。

```yulang
use std::bioc::vectors::*

my sites = rle_labels ["北","北","南","南","南"]
my ready = logical_runs [true,false,true] [1,3,1]
say: sites.fold_runs [] (\s v n -> s+[(v,n)])
say: sites.fold_run_pairs ready [] (\s v ok n -> s+[(v,ok,n)])
```

```text
[(北, 2), (南, 3)]
[(北, true, 1), (北, false, 1), (南, false, 2), (南, true, 1)]
```

[照合用のプログラム](../../tools/bioc/compare_runs.py)では S4Vectors の値、
区間長、終端、選択結果と R の統計量を比較する。
