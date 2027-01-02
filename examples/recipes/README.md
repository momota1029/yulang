# Python と R の例題を Yuami で解く

Python の標準ライブラリで解ける問題を70問、R の基本機能を使う問題を70問収録した。
各ファイルは独立したプログラムで、入力データを先に示し、最後の `say` で答えを出す。
外部データや追加パッケージは必要ない。

## まず1本動かす

リポジトリのルートで次を実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
target/debug/yuami run examples/recipes/selection/ratings.yu
```

[合格者の名前を選ぶ](selection/ratings.yu) 例では、点数から作った真偽値のリストを名前のリストに適用する。

```yuami
my people = ["Aki", "Yuki", "Haru"]
my passed = [72, 59, 80].map: \n -> n >= 60
say: people[passed].join ", "
```

出力は `Aki, Haru` になる。合格点を80に変えると `Haru` だけが残る。

## 他の言語から読み替えるとき

| やりたいこと | Python または R | Yuami |
| --- | --- | --- |
| 先頭3件 | Python の `xs[:3]` | `xs[..<3]` または `xs[..2]` |
| 末尾の要素 | Python の `xs[-1]` | `xs.last` は空なら `nil`、要素があれば `just` に包む |
| 対応する要素を組にする | Python の `zip(a, b)` | `a.zip b`。短い方の長さで止まる |
| 位置を付けて取り出す | Python の `enumerate(xs)` | `xs.enumerate` は0始まりの位置と値の組を返す |
| 3件目、1件目、3件目の順に読む | R の `x[c(3, 1, 3)]` | `x[[2, 0, 2]]`。全ての位置が有効である必要がある |
| 論理値で絞る | R の `x[x > 0]` | `x.filter: \v -> v > 0`。マスクを再利用するときは `x[mask]` と書き、長さをそろえる |
| 全要素に2を加える | R の `x + 2` | `x.map: \v -> v + 2` |
| 昇順に並べる、合計する | R の `sort(x)`、`sum(x)` | `use std::stats::*` の後で `sorted x`、`sum x` |

リストと文字列の範囲は有効な位置に切り詰める。整数の負の添字は範囲外になる。
文字列の位置は書記素単位で、`"yuami"[1]` の型は `char`、`"yuami"[1..1]` は `str`。
[結合文字と絵文字](selection/graphemes.yu) の Python 側は、比較のためにあらかじめ書記素に分けてある。
添字 `xs[[]]` は空の位置リストを渡す。型が `list bool` と決まっている場合は空でも長さを検査する。

## 答えを照合する

[Python の計算式](reference.py) と [R の計算式](reference.R) は作例のパスで引ける。
検査には Python 3.10 以上を使う。R の例も検査する場合は `Rscript` が必要になる。

```sh
python3 -B examples/recipes/check.py target/debug/yuami selection
python3 -B examples/recipes/check.py target/debug/yuami estimation
python3 -B examples/recipes/check.py target/debug/yuami
```

末尾の引数はパスの先頭部分で、`selection/letter` のように1問も指定できる。
省略すると全問を別々のプロセスで実行し、参照計算との対応漏れも検査する。
整数や文字列は一致を調べ、浮動小数点数は相対許容差 `1e-9`、絶対許容差 `1e-11` で比較する。
R の行列は行ごとのリストに変換する。順位の同点処理、標本と母集団の分散、
分位点の補間法などの選択は各例の計算式に示した。

## Python の例題

### [文字列の分解と組み立て](text/)

- [氏名から頭文字をつなぐ](text/initials.yu)
- [区切りの前後の空白を除く](text/trim_fields.yu)
- [ファイル名の末尾で拡張子を判定する](text/suffix.yu)
- [最後の区切りの後からファイル名を取り出す](text/path.yu)
- [最初に現れた区切りだけを置き換える](text/replace_first.yu)
- [末尾の4文字だけを残す](text/mask.yu)
- [結合文字を含む先頭の1文字を飛ばす](text/accent.yu)
- [最初の等号の後を値として読む](text/key_value.yu)
- [整数に変換できた項目だけを合計する](text/parse_sum.yu)
- [空欄を除いて単語数を求める](text/count_words.yu)

### [整数と繰り返し計算](numbers/)

- [1から8までの積を求める](numbers/factorial.yu)
- [最初の10個の三角数を並べる](numbers/triangular.yu)
- [正の約数を小さい順に並べる](numbers/divisors.yu)
- [ユークリッドの互除法で最大公約数を求める](numbers/gcd.yu)
- [10進の各桁の和を求める](numbers/digit_sum.yu)
- [世紀の境界を含む年からうるう年を選ぶ](numbers/leap_year.yu)
- [パスカルの三角形の漸化式で組合せを数える](numbers/choose.yu)
- [整数の累乗で64ビットの上限を越える](numbers/power.yu)
- [経過秒を時、分、秒に分ける](numbers/clock.yu)
- [2進の桁を上位から順に読んで整数に戻す](numbers/binary.yu)

### [リストの選別と組み合わせ](sequences/)

- [空のリストと重複を含むリストの要素数を比べる](sequences/length.yu)
- [重複を保ったまま合格点以上の点数を並べる](sequences/filter.yu)
- [範囲から3の倍数を選ぶ](sequences/multiples.yu)
- [直近3件の注文を新しい順に表示する](sequences/reverse.yu)
- [在庫切れの品目の位置を探す](sequences/enumerate.yu)
- [単価と数量の両方がある行だけで売上を計算する](sequences/zip.yu)
- [隣り合う2回の読み取り値の差を求める](sequences/pairwise.yu)
- [指定位置で前半と後半を入れ替える](sequences/split_at.yu)
- [最後のページに残った項目だけを取り出す](sequences/page.yu)
- [見出しを3文字に縮める](sequences/prefix.yu)

### [添字と書記素](selection/)

- [単語の2文字目を char として読む](selection/letter.yu)
- [結合文字と絵文字を一文字ずつ取り出す](selection/graphemes.yu)
- [文字数を越えた名前に省略記号を付ける](selection/abbreviate.yu)
- [末尾の一文字を先頭に移す](selection/rotate.yu)
- [指定された順で同じ値を複数回読む](selection/replicate.yu)
- [有効な項目だけを名前で取り出す](selection/active.yu)
- [指定のないときの選択結果を数える](selection/empty.yu)
- [表の行を並べ替え、同じ行を再利用する](selection/rows.yu)
- [点数から作ったマスクで名前を選ぶ](selection/ratings.yu)
- [指定された日の降水量を読み出す](selection/pick_records.yu)

### [辞書、集合、レコード](records/)

- [集合で重複を除いて番号を昇順に並べる](records/unique.yu)
- [除外対象の番号を飛ばす](records/blacklist.yu)
- [単価表にない品目を0円として合計する](records/inventory.yu)
- [数をキーにした辞書で出現回数を数える](records/frequencies.yu)
- [レコードのリストから列を取り出す](records/project.yu)
- [各明細の小計を合算する](records/bill.yu)
- [平均との差が最大の測定値を選ぶ](records/extrema.yu)
- [区分ごとに件数と総額を求める](records/group.yu)
- [欠けた測定値だけを既定値で埋める](records/sparse.yu)
- [番号とラベルの組を1行ずつ整形する](records/labels.yu)

### [小さなアルゴリズム](algorithms/)

- [入出金を順に反映し残高の履歴を作る](algorithms/scan.yu)
- [平方数のうち2桁のものを集める](algorithms/squares.yu)
- [連続する同じ値を一つにまとめる](algorithms/unique_runs.yu)
- [隣り合う2項を更新してフィボナッチ数を求める](algorithms/fib.yu)
- [小さい因数を持つ数を除いて素数を並べる](algorithms/primes.yu)
- [ホーナー法で多項式に値を代入する](algorithms/polynomial.yu)
- [2日連続の売上の最高額を求める](algorithms/adjacent_max.yu)
- [サイコロを2回振って和が7になる組を数える](algorithms/cartesian.yu)
- [空の行を含む表を行の順に平らにする](algorithms/flatten.yu)
- [4項目ずつに区切り、端数も残す](algorithms/chunks.yu)

### [日常のデータ処理](workflows/)

- [区切り文字付きの表から売上列を選んで合計する](workflows/csv.yu)
- [点の列を縦横それぞれの座標に分ける](workflows/coordinates.yu)
- [開始時刻と終了時刻から合計分数を出す](workflows/durations.yu)
- [送料無料になるまでの不足額を並べる](workflows/shipping.yu)
- [月ごとの日数から各月の初日の通算日を求める](workflows/days.yu)
- [長方形の表で行と列を入れ替える](workflows/transpose.yu)
- [件数が異なる2店舗の平均時間を求める](workflows/weighted_score.yu)
- [エラー行だけを行番号付きで抜き出す](workflows/log_lines.yu)
- [華氏から摂氏へ換算する](workflows/unit_conversion.yu)
- [新記録が出た日だけを1始まりで返す](workflows/running_peak.yu)

## R の例題

### [要約統計と点推定](summaries/)

- [平均と中央値が外れ値から受ける影響を比べる](summaries/location.yu)
- [分母を標本数と標本数引く1にした分散を比べる](summaries/sample_variance.yu)
- [測定値から標本平均を引く](summaries/center.yu)
- [標本標準偏差を使って標準化する](summaries/standardize.yu)
- [人数を重みとして全体の平均点を推定する](summaries/weighted.yu)
- [上下の各2割を除いた平均を求める](summaries/trimmed.yu)
- [3期間の倍率から1期間あたりの成長率を求める](summaries/geometric.yu)
- [往復の距離が等しいときの平均速度を求める](summaries/harmonic.yu)
- [正負のずれから二乗平均平方根を求める](summaries/rms.yu)
- [平均の標準誤差を推定する](summaries/standard_error.yu)

### [順位と分位点](ordering/)

- [同じ値の順序を保って並べ替え位置を返す](ordering/stable.yu)
- [小さい順に並べて下位3件を取り出す](ordering/sort.yu)
- [同点に平均順位を割り当てる](ordering/rank.yu)
- [補間を含む四分位点を求める](ordering/quartiles.yu)
- [反応時間の四分位範囲を求める](ordering/iqr.yu)
- [定数倍する前の中央絶対偏差を求める](ordering/mad.yu)
- [同じ観測値が複数ある経験分布関数を評価する](ordering/empirical_cdf.yu)
- [最頻値が複数あるときにすべて列挙する](ordering/modes.yu)
- [同点を含む順位相関を求める](ordering/spearman.yu)
- [2人の順位の一致度を求める](ordering/kendall.yu)

### [時系列と移動窓](series/)

- [前日からの差を求める](series/diff.yu)
- [2日離れた値の差を求める](series/lag.yu)
- [直前の値に対する増減率を求める](series/growth.yu)
- [日ごとの増減から残高をたどる](series/balance.yu)
- [倍率を順に掛け合わせる](series/compound.yu)
- [観測開始からの最低気温をたどる](series/record_low.yu)
- [観測開始からの最高気温をたどる](series/record_high.yu)
- [直近3日間の降水量を合計する](series/moving_total.yu)
- [3点がそろった位置から移動平均を求める](series/moving_mean.yu)
- [移動中央値で単発の外れ値をならす](series/moving_median.yu)

### [行列計算](matrix/)

- [二つのベクトルの内積を求める](matrix/dot.yu)
- [行列を列ベクトルに掛ける](matrix/linear_map.yu)
- [長方形の行列を掛ける](matrix/product.yu)
- [列どうしの内積を表にする](matrix/column_gram.yu)
- [行どうしの内積を表にする](matrix/row_gram.yu)
- [正定値行列を下三角行列とその転置の積に分解する](matrix/cholesky.yu)
- [連立一次方程式を解く](matrix/solve.yu)
- [正定値行列の逆行列を求める](matrix/inverse.yu)
- [行列式の自然対数を求める](matrix/logdet.yu)
- [一度の分解で二つの右辺について解く](matrix/reuse.yu)

### [表の行選択と欠測値](tables/)

- [観測値を指定した順番で取り出す](tables/permute.yu)
- [正の差分だけを残す](tables/positive.yu)
- [得点の昇順に別の列を並べ替える](tables/sort_column.yu)
- [同じ行を複数回含む再標本の平均を求める](tables/resample.yu)
- [複数の条件でデータを絞り込む](tables/exclude.yu)
- [欠測した行を除いて測定値を選ぶ](tables/complete.yu)
- [観測値の平均で欠測を補う](tables/impute.yu)
- [地区ごとの売上合計を求める](tables/group_totals.yu)
- [売上の上位2件に対応する番号を取り出す](tables/top.yu)
- [全測定値のずれを同じ量だけ補正する](tables/correct.yu)

### [回帰、相関、予測誤差](estimation/)

- [説明変数と観測値の標本共分散を求める](estimation/covariance.yu)
- [ピアソンの相関係数を求める](estimation/correlation.yu)
- [回帰直線の切片と傾きを推定する](estimation/slope.yu)
- [外れ値を含む直線の傾きを2点間の傾きの中央値で推定する](estimation/robust.yu)
- [回帰直線上の当てはめ値を取り出す](estimation/fitted.yu)
- [未観測の2地点で値を予測する](estimation/predict.yu)
- [観測値と当てはめ値の差を調べる](estimation/residuals.yu)
- [二乗平均平方根誤差を求める](estimation/rmse.yu)
- [単回帰の決定係数を求める](estimation/r_squared.yu)
- [観測ごとに重みを変えて直線を推定する](estimation/weighted_fit.yu)

### [区間推定と検定](inference/)

- [標本平均の95%信頼区間を求める](inference/mean_ci.yu)
- [基準値からの平均のずれを検定する](inference/one_sample.yu)
- [対応のある2回の測定から平均変化量を推定する](inference/paired.yu)
- [分散の異なる2群をウェルチの方法で比べる](inference/welch.yu)
- [相関係数が0という仮説を検定する](inference/correlation_test.yu)
- [20回中14回成功した試行で成功率を推定する](inference/binomial.yu)
- [二項比率の正確な信頼区間を求める](inference/exact_ci.yu)
- [二項比率のウィルソン区間を求める](inference/wilson.yu)
- [複数の検定結果をホルム法で補正する](inference/holm.yu)
- [ベンジャミニ・ホッホベルク法で補正する](inference/bh.yu)
