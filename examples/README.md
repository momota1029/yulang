# Yuami のスクリプト

[Python と R の例題を Yuami で解く](recipes/README.md) に、文字列、リスト、表、統計などの作例140本と照合手順をまとめた。

[JavaScript と React の例題](web-recipes/README.md) には、配列操作や状態更新を試す48本と、
ブラウザで操作できる買い物かごや検索などのアプリ4本がある。

リポジトリ直下で実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
target/debug/yuami run -e 'say: 40 + 2'
printf '%s\n' 'say: 40 + 2' | target/debug/yuami run
target/debug/yuami run examples/showcase.yu
target/debug/yuami run --print-roots examples/05_undet_all.yu
target/debug/yuami run --print-roots examples/06_undet_once.yu
target/debug/yuami run examples/09_optional_record_args.yu
target/debug/yuami run --print-roots examples/10_effect_handler.yu
target/debug/yuami run examples/07_junction.yu
target/debug/yuami run examples/11_attached_impl.yu
target/debug/yuami run examples/effect-hygiene/01_higher_order_inference.yu
target/debug/yuami run --print-roots examples/effect-hygiene/02_local_sub_handler.yu
target/debug/yuami run examples/playground/tour.yu
target/debug/yuami run examples/playground/string-match.yu
target/debug/yuami run examples/playground/config.yu
target/debug/yuami run examples/playground/nondet-list.yu
target/debug/yuami run examples/playground/nondet-once.yu
target/debug/yuami run examples/playground/nondet-queue.yu
target/debug/yuami run examples/playground/list-update.yu
target/debug/yuami run examples/playground/all-paths.yu
target/debug/yuami run examples/playground/step-search.yu
target/debug/yuami run examples/playground/msplit.yu
target/debug/yuami run examples/playground/interleave.yu
target/debug/yuami run examples/playground/fair-bind.yu
target/debug/yuami run examples/playground/recursive-lists.yu
target/debug/yuami run examples/playground/list-ports.yu
target/debug/yuami run examples/playground/interval-choice.yu
target/debug/yuami run examples/playground/local-echo.yu
target/debug/yuami run examples/playground/error-wrap.yu
target/debug/yuami run examples/playground/record-choice.yu
target/debug/yuami run examples/playground/polymorphic-depth.yu
target/debug/yuami run web/playground/examples/yulang2-button.yu
cargo test --locked -p yu-core --features syntax --test scripts --test junction --test script_blocks --test attached_impl --test script_apply --test script_order --test script_patterns --test script_surface --test script_modules --test script_rule --test script_choice --test script_weak --test script_aliases --test script_handlers --test script_lists --test script_escape --test script_msplit --test script_tail --test script_fair --test script_bind --test script_layout --test script_list_ports --test script_families --test script_echo --test script_errors --test script_packets --test script_poly --test script_suffix
```

`run` は標準出力に書かれた内容を表示する。例えば既定引数の例では
`6`、`2`、`12`、`12` が順番に出る。入力に `-` を指定すると標準入力を読む。
`run` では `-e SOURCE`、`--eval SOURCE`、`--eval=SOURCE` の形式で直接コードを
指定できる。入力を省略した場合は標準入力が端末でなければそこから読む。
ファイル、標準入力、直接指定のうち複数を指定すると実行前にエラーになる。
`run --print-roots` でトップレベルの各式の結果も表示できる。
`check` は同じコード生成までを行い、ホストへの出力を実行しない。

## ローカルライブラリを原稿ごとに固定する

[版の選択と更新の作例](realm-band-cache/README.md) では、同じ補助ファイルを使う
2 本の原稿のうち片方だけに版を固定する。新しい版を登録した後、出力の違いと
`yuami lock --update` による切り替えを確かめられる。

[GitHub と自分の HTTPS サーバーでの配布](realm-band-cache/remote.md) では、
同じ 2 版から静的サイトを作る手順と、`fetch` と `lock --update` の違いを説明する。

## 統計ライブラリでデータを分析する

```sh
target/debug/yuami run examples/stats/overview.yu
target/debug/yuami run examples/stats/fit.yu
```

[統計ライブラリの使い方と関数一覧](stats/README.md)に、欠損のある表を使った群別集計、
検定、分布関数、再標本化、回帰と予測、多変量解析、生存時間解析の例をまとめた。
`use std::stats::*` で記述統計を読み込み、用途に合わせて各モジュールを追加する。

行列と注釈を一緒に扱うときは [`std::bioc` の例](bioc/README.md)を参照。
[PCAtools 形式の主成分分析](bioc/pcatools.md)では、測定項目を行、観測地点を列に並べ、
得点と負荷量を [YuMark の図](yumark_statistics/pcatools.yu)にする。

## 直交する説明変数で回帰係数を求める

```sh
target/debug/yuami run examples/14_orthogonal_regression.yu
```

[16 行の例](14_orthogonal_regression.yu) は、切片、説明変数 `u`、`v` の順に
列を並べる。列はどの二つを選んでも内積が 0 で、各列の二乗和は 16 になる。
そのため各列 `x` の係数は `(dot x response) / (dot x x)` で個別に求められる。
列が直交しない表では、この計算で一般の最小二乗解は求まらない。

`design * beta` が予測値のベクトルになる。観測値との差をとり、残差同士の内積を
行数で割ると、学習に使った行での平均二乗誤差が得られる。出力はどちらも有理数である。

```text
vec [2/1, 3/1, -1/1]
1/1
```

## 分割した表からグループごとの平均と分散を求める

```sh
target/debug/yuami run examples/15_grouped_moments.yu
```

[グループ集計の例](15_grouped_moments.yu) は、回帰の例から `u` と応答の 2 列を取り出し、
16 行を 6 行、5 行、5 行に分ける。中央のまとまりには両方のグループが現れる。
`add_rows` は前の集計結果を受け取り、各行の `u` に対応するグループだけを更新する。

各グループに件数、合計、平均、偏差平方和を持たせる。新しい値を `x` とすると、
偏差平方和には `(x - 更新前の平均) * (x - 更新後の平均)` を足す。
この例では両群とも空でない。最後に偏差平方和を件数で割り、母分散を求める。

| u | 件数 | 合計 | 平均 | 母分散 |
| ---: | ---: | ---: | ---: | ---: |
| −1 | 8 | −8 | −1 | 2 |
| 1 | 8 | 40 | 5 | 2 |

表は数学上の値を示す。`float` の実行では、後者の平均と分散にそれぞれ
約 8.9 × 10⁻¹⁶ と 4.4 × 10⁻¹⁶ の丸め誤差がある。行の順序を保ったまま区切りを変えても、
各グループで行う計算の順序は変わらない。

## ファイルの整数 2 列からグループ別の件数と合計を求める

```sh
target/debug/yuami run examples/16_grouped_file.yu
target/debug/yuami run examples/16_grouped_file.yu -- examples/grouped-input.csv
```

[ファイル集計の例](16_grouped_file.yu) は `std::io::file::fold_lines` で
[入力](grouped-input.csv)を読み、値が 5,000 以上の行を選ぶ。行の形式は `キー,値`。
キーは 0 から 999、値は十進整数で、ヘッダーと引用符は使わない。引数で別のファイルも指定できる。
列数の誤り、整数への変換失敗、範囲外のキーは異常終了になる。
最後の改行の後に渡される空の断片は数えない。

出力は該当するキーごとの `(キー, 件数, 合計)` と、全体の `(件数, 合計)`。
キー 5 には 5,000 と 5,100 の 2 行がある。

```text
(0, 1, 5001)
(5, 2, 10100)
(999, 1, 8000)
(4, 23101)
```

## 二つのファイルで重回帰と二値分類を学習・評価する

```sh
target/debug/yuami run examples/21_streaming_fit.yu
target/debug/yuami run examples/21_streaming_fit.yu -- examples/fit-train.csv examples/fit-test.csv
```

[例 21](21_streaming_fit.yu) は[訓練用の 16 行](fit-train.csv)だけで二つのモデルを学習し、
[評価用の 8 行](fit-test.csv)で予測を検算する。自分のデータを使うときは訓練と評価の順に
二つのパスを渡す。どちらもヘッダーや引用符を付けず、各行に `u,v,y,label` の順で書く。

```text
-1,-2,2,0
1,0,4,1
```

`u` と `v` が説明変数、`y` が重回帰の目的変数、`label` が分類の正解（整数 0 か 1）。
前の 3 列は整数部の絶対値が 10¹² 以下、小数部があれば 1〜12 桁の十進数を使う。
指数表記や欠損値には対応しない。結果を丸めると次のようになる。

| 出力 | 同梱データでの値 |
| --- | --- |
| 重回帰の係数（切片、u、v） | 2, 3, −1 |
| ロジスティック回帰の係数（同じ順） | 0, 1.098612, 0 |
| 訓練ファイルの走査回数 | 5 |
| 評価行数と RMSE | 8 行、1 |
| 平均対数損失（自然対数） | 0.562335 |
| 真陰性、偽陽性、偽陰性、真陽性 | 3, 1, 1, 3 |

[例 14](14_orthogonal_regression.yu) で使った列の直交性は必要ない。行を読むたびに
QR 分解を更新し、ロジスティック回帰は反復ごとに同じ訓練ファイルを読み直す。
実行中はファイルの内容を変えないこと。評価ファイルは最後に 1 回だけ読む。
陽性確率が 0.5 以上ならクラス 1 とする。列の区別が難しい場合や 25 回の走査で
収束しない場合は異常終了する。[数値計算と検証の範囲](../notes/verification/2026-12-20-streaming-fit.md)も参照。

## ファイルの列数に合わせて二つのモデルを学習する

```sh
target/release/yuami run examples/22_variable_fit.yu
target/release/yuami run examples/22_variable_fit.yu -- examples/fit-train.csv examples/fit-test.csv
target/release/yuami run examples/22_variable_fit.yu -- examples/fit-train.csv examples/fit-test.csv --reread
target/release/yuami run examples/22_variable_fit.yu -- --group-split examples/fit-groups.csv --drop-missing
```

[例 22](22_variable_fit.yu) は見出しや引用符のないカンマ区切りの表で、右端の 2 列を
連続値の目的変数と 0/1 のラベルとして読む。それより左に説明変数を並べる。
たとえば次の 1 行は、説明変数が 3 個、目的変数が 4.5、ラベルが 1 になる。

```text
-1,0,2,4.5,1
```

切片は自動的に入る。説明変数が 0 個なら切片だけを推定する。列数は最初の訓練行で決まり、
以降の訓練・評価の全行に同じ列数を要求する。二つの入力の列の順序もそろえる。
係数は切片、説明変数の順にリストで出力する。同梱の 2 列のデータでは例 21 と同じ値を
丸め誤差の範囲で得る。

説明変数と連続値の目的変数には例 21 の十進数に加え、`1e-9`、`-1.5E+2` のような
指数表記を使える。仮数は例 21 と同じ制限で、指数は整数の −12〜12、指数を適用した
結果の絶対値は 10¹² 以下とする。ラベルは引き続き整数の 0 か 1 に限る。

### 欠損行を除く

前後の空白を除いて空の欄と `NA` は欠損として扱い、既定では異常終了する。
パスの後に `--drop-missing` を付けると、説明変数・目的変数・ラベルのどれかが
欠けた行を両モデルから除き、`omitted train rows` と `omitted test rows` に
それぞれの除外行数を出す。反復回数によらず 1 行を 1 回だけ数える。
最初の訓練行が欠損を含んでも列数の基準にする。列数の違い、欠損以外の不正な値、
訓練・評価の片方でも有効な行がない場合は異常終了する。空行は読み飛ばす。

### 同じグループの全行を片側に割り当てる

`--group-split` に続けて 1 ファイルを渡すと、各行の先頭にグループ ID を 1 列追加した形で読む。
例として `P001,-1e0,-1,-1,1` の ID は `P001`、説明変数は 2 個である。
同じ患者や同じ骨格をまとめるには、あらかじめ同じ ID を付ける。
前後の空白を除いた文字列で区別するため、`01` と `1` は別の ID である。
ID は説明変数には含めない。ID の欠損は `--drop-missing` を付けても異常終了する。

ID だけで訓練と評価を決めてから、欠損行を処理する。分割自体は全 ID の記録を要さず、
同じ ID は行順にかかわらず同じ側に入る。約 8 対 2 はグループ数の目安であり、
行数や陽性率はそろえない。少数のグループでは一方が空になることもある。
[同梱の表](fit-groups.csv) では 10 グループのうち P004 と P009 が評価側に入る。
上のコマンドで両側から各 1 行を除き、`train rows 16`、`test rows 8` を得る。
[分割方法と検査結果](../notes/verification/2026-12-20-group-holdout.md)も参照。

### 係数の信頼区間と p 値を調べる

```sh
target/release/yuami run examples/22_variable_fit.yu -- --report
target/release/yuami run examples/22_variable_fit.yu -- train.csv test.csv --report
target/release/yuami run examples/22_variable_fit.yu -- --group-split examples/fit-groups.csv --drop-missing --report
```

`--report` を付けると、切片を 0 番、説明変数を左から 1 番以降として、
係数ごとに標準誤差、95% 信頼区間、検定統計量、係数が 0 という帰無仮説の両側 p 値を出す。
同梱の表の出力を丸めた例を示す。

| 係数 | 推定値 | 標準誤差 | 95% 信頼区間 | 統計量 | p 値 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 重回帰の切片 | 2 | 0.27735 | [1.40082, 2.59918] | t = 7.21110 | 0.00000684 |
| ロジスティック回帰の第 1 説明変数 | 1.09861 | 0.57735 | [−0.03297, 2.23020] | z = 1.90285 | 0.05706 |

重回帰は独立・等分散の正規誤差を仮定し、採用した訓練行数から切片を含む係数の個数を
引いた自由度の t 分布を使う。残差の自由度がない場合と残差が数値的に無視できる場合は
`NA` を出す。通常のロジスティック回帰は対数オッズの係数に対する大標本の Wald 近似を使う。
極小の p 値は `<1e-280` と表示する。多重検定の補正は行わない。

### 完全分離がある表で区間と検定を求める

完全分離などで通常の推定が止まる場合は、パスの後に `--firth` を付けて
ロジスティック回帰に Firth 補正を指定できる。自動では切り替わらない。
`--firth --report` では補正後の区間と検定を省き、`NA` を出す。
それらも求める場合は `--profile` を使う。この指定には `--firth` と `--report` が含まれる。

```sh
target/release/yuami run examples/22_variable_fit.yu -- --profile
target/release/yuami run examples/22_variable_fit.yu -- train.csv test.csv --profile
```

元の単位の係数を一つ固定し、他の係数を推定し直す。罰則付き尤度比から、対数オッズの
係数の 95% 信頼区間と係数が 0 という仮説の検定統計量 `LR`、近似 p 値を求める。
同梱の表の `logistic[1]` では区間が [−0.04453, 1.98166]、LR が 3.47576、p 値が 0.06227 になる。
重回帰の推定法は変わらない。係数ごとに帰無値と両端を探すので訓練行を何度も走査する。
`logistic passes` は最初の推定の更新回数だけを数える。

### 同じ患者の反復測定をまとめて標準誤差を求める

```sh
target/release/yuami run examples/22_variable_fit.yu -- --group-split examples/fit-groups.csv --drop-missing --cluster
```

同じ患者の行を片側にまとめても、患者内の相関は残る。`--cluster` は分割に使った ID ごとに
訓練行の寄与を合計し、両モデルの標準誤差・区間・検定にクラスター頑健分散（CR1S）を使う。
係数の推定値は変わらない。採用した訓練群数を G とし、自由度 G−1 の t 分布で近似する。
群間の独立を仮定する。特に群が少ない場合は近似の精度に注意が必要になる。
同梱の例は訓練 16 行、8 群、自由度 7 で、重回帰の切片の標準誤差は約 0.406 になる。
2 群未満、残差の自由度がない場合、群ごとの寄与の変動が数値的に無視できる場合は `NA` を出す。

`--cluster` は `--report` を含み、`--group-split` を必要とする。`--firth`、`--profile`
とは併用できない。どちらの推論でも `--drop-missing` と `--reread` を使える。
[推論の計算式と照合結果](../notes/verification/2026-12-20-profile-cluster.md)も参照。

### 閾値と予測確率を調べる

`--report` は評価行の陽性率、正解率、適合率、再現率、予測確率とラベルの二乗誤差の
平均（Brier スコア）も出す。`PR` の行は閾値を 100% から 0% まで 1 ポイント刻みで下げた
ときの予測陽性数、真陽性数、適合率、再現率である。分母が 0 の比率は `NA` になる。
`calibration` は予測確率を 10 等分し、各区間の件数、平均予測確率、実際の陽性率を示す。
区間 0 は [0, 0.1)、最後の区間 9 は [0.9, 1] で、空の区間は省く。

閾値 0.5 での正解率には、学習と独立に同じ分布から得た独立な評価行を仮定して、
Hoeffding の不等式による保守的な 95% 区間を付ける。グループ分割時にはこの区間を省く。
評価結果から閾値やモデルを選んだ場合、選択後の性能を測るには別の評価データが必要になる。

通常推定の係数表に含まれる数値誤差は [Arb による外部検証](../notes/verification/2026-12-20-fit-report.md)
で調べられる。完全分離の 2 行と反復測定の合成表についても
[区間演算での検証](../notes/verification/2026-12-20-profile-cluster.md#数値の区間検証)がある。
通常の実行に Python は不要である。

### 学習と一時領域

各説明変数から最初に採用した訓練行の値を引き、訓練中の最大絶対偏差で列ごとに尺度をそろえて解く。
暦年のように大きな共通部分を持つ列や、単位の異なる列を一緒に使うためである。
出力する切片と傾きは元の単位に戻す。評価行は前処理の基準や係数に影響しない。
定数列、ランク不足、数値的に区別しにくい列があると異常終了する。

ロジスティック回帰は更新の全幅を試し、訓練損失が増える場合に幅を半減する。
損失を比較する場合は訓練行を追加で走査する。更新幅を 32 通り試しても受理できないとき、
または通常の推定で 25 回の更新を経ても収束しないときは異常終了する。
Firth 補正では罰則を含む損失で判定し、反復上限を 100 回とする。各候補の重み付き QR と
損失の計算のため、訓練行を追加で走査する。通常の推定で `--report` を指定した場合も、
最終係数での標準誤差を求めるため訓練行を 1 回追加で走査する。
[合成表での照合](../notes/verification/2026-12-20-fit-stability.md)に手順と限界を記す。

既定では訓練ファイルを 1 回だけ読み、[float_rows](../lib/std/io/float_rows.yu) に
ラベル、切片、原点を引いた説明変数を保存する。2 回目以降は同じ順に保存した行を使う。
`logistic passes` はモデルの更新回数を表す。評価用のファイルは最後に 1 回読む。
`--group-split` では同じファイルを訓練時と評価時に 1 回ずつ走査し、採用した訓練行だけを保存する。
`--cluster` ではさらに 1 回、群別の集計のために入力ファイルを読む。採用した訓練群の
ID と、各群につき両モデルの係数の個数分の集計値をメモリに保持する。

ネイティブ実行では、まとまった行を一時ファイルに移し、学習の終了時に破棄する。
保存量の目安は 1 行につき 8 ×（説明変数の数 + 2）バイト。
16 列の説明変数がある 1 億行では約 14.4 GB（13.4 GiB）の一時領域を見込む。
Linux では `df -h "${TMPDIR:-/tmp}"` で空き容量を調べ、必要なら書込み可能な
ディスク上のディレクトリを `TMPDIR` に指定する。メモリ上の一時領域ではファイルも容量を消費する。
訓練データの一時コピーを避けたい場合は、パスの後に `--reread` を付ける。
`--drop-missing` と併用でき、順序は問わない。更新と損失比較の各走査で入力を読み直し、
`--group-split` なら同じ ID で再度分割する。実行中にファイルの内容を変えないこと。

どちらも [`qr_update`](../spec/04b-arrays.md) に最大 128 行ずつ渡し、ファイルの順に
QR 分解を更新する。初回は線形回帰とロジスティック回帰の応答を右端の 2 列に置き、
以降は重み付きの応答を 1 列だけ置く。各回の末尾に残った行も反映してから係数を求める。
切片を含む列数を p とすると、上三角の状態と追加行に使う領域は O(p² + 128p) である。
[ブロック再利用の比較](../notes/verification/2026-12-20-training-blocks.md)と
[回帰の検証記録](../notes/verification/2026-12-20-variable-fit.md)を参照。

## ファイルを読み、集計と編集を試す

```sh
target/debug/yuami run examples/config-file-text/config_read.yu
target/debug/yuami run examples/config-file-text/log_stats.yu
target/debug/yuami run examples/config-file-text/slowest.yu -- examples/config-file-text/access.txt
target/debug/yuami run examples/config-file-text/errors.yu -- examples/config-file-text/events.txt
target/debug/yuami run examples/config-file-text/file_edit.yu
```

- [設定の読み取り](config-file-text/config_read.yu)はコメントと空行を除き、
  キーと値の組を出現順に残す。`port` は 8080、コメントと空行は各 2 行になる。
- [ログ集計](config-file-text/log_stats.yu)は `std::io::file::fold_lines` でファイルを分割して読む。
  `GET /api` で始まり、
  応答時間を読み取れた 3 件の合計 120 ms と最大 72 ms を出力する。
- [最も遅いリクエスト](config-file-text/slowest.yu)は
  `~"GET /api/:resource took :duration ms{ending = ..}"` で 1 行から名前と時間を取り出す。
  `--` の後にファイルを複数並べると、ファイルごとに集計する。
  末尾は LF、CRLF、改行なしを認め、最大値が同じなら先に出た名前を残す。
  見本では `requests=3 total=120ms peak=72ms /api/orders` になる。
  [画面で下限を変える例](../apps/yumark-app/examples/latency.yu)もある。
- [集計だけを配る紙面](config-file-text/latency/README.md)は複数のログを一度ずつ読み、
  0〜100 ms の各下限で残る件数と合計を求める。表から PDF と、下限を動かせる HTML を組む。
- [エラー行の抽出](config-file-text/errors.yu)は
  `~"{stamp = ..}|{level = ..}|{message = ..}"` で時刻、種別、本文を取り出す。
  [見本](config-file-text/events.txt)では種別が `ERROR` の 2 行を表示する。
  本文にある `|` は残り、`INFO` の本文に `ERROR` があっても数えない。
- [応答時間とエラーの記録](config-file-text/report.yu)は二つのファイルを 1 行ずつ読み、
  件数、合計時間、最長の応答、最初のエラーを HTML に出力する。
  ログの本文は HTML のテキストとしてエスケープする。
- [ファイル編集](config-file-text/file_edit.yu)は実行のたびに
  `examples/config-file-text/todo.txt.tmp` を上書きする。
  元の `todo.txt` をコピーし、各行の最初の `todo:` を `done:` に置き換える。

## 構造体に保存した関数の効果を調べる

[Yumark の例](yumark_effectful_injection_capstone.yu) は Y2 の原文を使う。
同じ文書の中に HTML と Markdown 用の関数を保存する。
`make_doc()` は時計を読まない。文書をたどって各 field の関数を呼ぶと
それぞれ一度ずつ `std::time::clock::now()` が実行される。
HTML の戻り値は `html_node`、Markdown は `str` になる。

```sh
target/debug/yuami run --host native --print-roots examples/yumark_effectful_injection_capstone.yu
```

## 一つの引用を HTML と印刷用の段落列に描く

[二段落の例](yumark_blocks.yu)は同じ `doc` を二度描く。`web()` は HTML の本文を
エスケープし、`layout()` は組版に渡す前の文字列を段落ごとに保存する。

```sh
target/debug/yuami check --types-full examples/yumark_blocks.yu
target/debug/yuami run examples/yumark_blocks.yu
```

```text
<p>行間と余白</p><p>0 &lt; x &amp;&amp; x &lt; 1</p>
[行間と余白, 0 < x && x < 1]
```

二段落の描画結果を受け取るのは、それぞれ `RenderBlock html (blocks str)` と
`RenderBlock paper (blocks flow_box)` の実装である。空の引用 `'{}` でも
同じ実装に空リストを渡す。一段落だけのとき、この呼び出しはない。

## 原稿の中で図を描く

[平方和とノルム](yumark_math.yu)は、原稿内で `\my norm x = '$lr(|| \x ||)$;` を定義する。
数式だけを置いた段落、本文を分ける別行式、二行の等号を揃えた式をブラウザで見比べられる。

```sh
target/debug/yuami run examples/yumark_math.yu > /tmp/yumark-math.html
```

## 図形・接続・グラフを組版する

[一つの波から花を描く](yumark_graphics/README.md)は、同じ Yuami の関数から
極座標の花と直交座標のグラフを描き、計算の手順を図で示す。
`std::mark::drawing`、`diagram`、`plot` を使った一ファイルの例で、
PDF、HTML、ライブプレビューに同じ原稿を使える。
[定理・表・文献の使い分け](yumark_packages/README.md)も参照。

## 描いた絵をクリックする

[`std::game` で最初のゲームを書く](window/README.md#最初のゲームを書く)。
[TAP](window/tap.yu) はフレームごとの入力、物理、当たり判定、効果音を一つのファイルで扱う。
[NIGHT POST](window/night_post.yu) はキーボードで飛行機を操り、失敗したところまで巻き戻して遊び直せる。
スプライト、カメラ、シーンと時間の扱いは[作例の解説](window/README.md#夜の空を飛ぶ)を参照。
[STARFIELD](window/starfield.yu) は[一枚の PNG](window/star.png)を使い回し、クリックで星を結んで星座を描く。
[LANTERN ISLES](window/lantern_isles.yu) は[スプライトシートとタイルマップ](window/README.md#一枚の絵から島を作る)で二つの島を描き、歩いて三つの灯りを集める。
E で[島のマップエディタ](window/README.md#島のマップエディタ)を開き、地形を塗り替えてその場で遊べる。
[スライムと宝箱の振る舞いを書く](window/README.md#スライムと宝箱の振る舞いを書く)では、宝箱の報酬を変えて同じ道を歩き直す。
[`--watch` で遊びながらルールを書き換える](window/README.md#遊びながらルールを書き換える)と、歩いている途中でスライムの倒し方を変えられる。
[スライムの次の一手を調べる](window/README.md#スライムの次の一手を調べる)には、敵をクリックして巡回先と接触後の宝石数を見る。
[値を変えて続きを遊ぶ](window/README.md#値を変えて続きを遊ぶ)では、停止中に宝箱の開閉や宝石数を変更して同じ道を試す。
[戦闘の前まで巻き戻す](window/README.md#戦闘の前まで巻き戻す)では、倒したスライムの一歩手前に戻り、ルールを変えてもう一度戦う。
[GPUI の窓で遊ぶ PAPER BEAT](window/README.md) では、点を押すと線の色が変わる。
[CHIMES](window/chimes.yu) では、二つの予測軌道を比べながら球を落として五つのピンを鳴らす。
重力と反発を計算し、衝突の速さと位置から音量と左右のバランスを決める。
[最小例](window/follow.yu) と、[一つの入力待ちから左右の両方を試す例](window/replay.yu) もある。
[同じ盤面から投げ分ける例](window/futures.yu) では、当たったピン、球の位置、音の履歴を窓を開かずに比べられる。

## 図と台詞から動画を作る

[組版言語で、作曲。](yumark_movie/README.md) は Yuami の数列を図と旋律の両方に使う 44 秒の動画。
[完成版を見る](yumark_movie/previews/paperbeat.mp4?raw=true) · [原稿を読む](yumark_movie/paperbeat.yu) · [12 平均律と 53 平均律を聴き比べる](yumark_movie/previews/third.mp4?raw=true)

[音に合わせて文字と図を動かす](yumark_movie/beats.md)では、曲から発音位置を拾う場面と三連符を指定する場面を一つの原稿に書く。

[星を一筆で描く](yumark_movie/stars.yu)では、点を結ぶ順序を Yuami で計算する。
紙面の星と動画で動くペンが同じ座標を使う。ずんだもんが数字を読むたびに次の頂点に着く。

## SVG を返す描画関数を自分で書く

[可換図式の例](yumark_drawing.yu)の末尾には `\drawing({ … })` がある。
中の `my a = node(60, 48, "A")` で頂点を置き、`arrow(a, b, "f")` で二点を結ぶ。
単独の段落では幅 480、高さ 360 の SVG になる。前後に本文を添えると行内用の大きさになる。

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
out=${CARGO_TARGET_DIR:-target}
"$out/debug/yuami" run examples/yumark_drawing.yu > "$out/square.svg"
python3 -B tools/census/yumark_drawing.py "$out/debug/yuami"
```

この例では中心間の距離が 62 以上の水平または垂直な矢印を描ける。
関数と描画の実装は同じファイルの `...` より前にある。

## 同じ原稿から HTML と印刷用の段落列を出す

[出力を切り替える例](yumark_cli.yu)は、`...` より前の `case` で引数を読む。
`--` より後の引数を受け取るのは原稿側の `args::get()` である。
両方の描画に必要な辞書を検査した後、選んだ方だけを実行する。

```sh
cargo build --locked -p yu-core --features syntax --bin yuami
cargo build --locked -p yu-core --features pdf --example typeset
out=${CARGO_TARGET_DIR:-target}
src=examples/yumark_cli.yu
"$out/debug/yuami" check --types-full "$src"
"$out/debug/yuami" run "$src" -- --format html > "$out/book.html"
"$out/debug/yuami" run "$src" -- --format paper > "$out/book.flow"
FONT=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
"$out/debug/examples/typeset" --pdf "$FONT" examples/yumark_window.json "$out/book.pdf" --ordered-map "$src" < "$out/book.flow" > "$out/book.json"
```

HTML では本文の `<` と `&` をエスケープする。印刷用には各段落の UTF-8 バイト数と
本文を順に書く。最後のコマンドが PDF と原稿の位置を引ける JSON を作る。

## Yumark の原稿を A5 の PDF に組む

[十三行をどこで切るか](yumark_paper.yu)は、二つの改ページ案の余白費用を
Yuami の式で計算し、その結果を本文に埋め込む。次の例はリポジトリ直下で実行する。
`FONT` に IPAex 明朝のファイルを指定する。

```sh
FONT=/usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
cargo build --locked -p yu-core --features syntax --bin yuami
cargo build --locked -p yu-core --features pdf --example typeset
out=${CARGO_TARGET_DIR:-target}
"$out/debug/yuami" run examples/yumark_paper.yu --host native > "$out/paper.flow"
"$out/debug/examples/typeset" --pdf "$FONT" examples/yumark_paper.json "$out/paper.pdf" < "$out/paper.flow"
```

[紙面の設定](yumark_paper.json)の寸法はポイント単位。用紙の幅と高さが `width` と
`height`、左右と上下の余白が `margin_x` と `margin_y`、字号と行送りが `size` と
`leading` である。`running_title` を省くと柱が消え、`folios` を `false` にすると
ページ番号が消える。設定を変えたら最後のコマンドだけで再組版できる。

`links` の各項目は、0 始まりの段落番号 `paragraph`、その本文の UTF-8 バイト範囲
`bytes`（`start` を含み `end` を含まない）、HTTPS 宛先 `uri` を持つ。
見本のリンクは最終段落の「Yumark の改行と改ページの仕様」を指す。本文を書き換えたら
[描画後の文字列](../notes/verification/2026-12-17-yumark-lines.md)で範囲を取り直す。
フォントファイルは同梱しない。

### 和文の字間と改ページを比較する

上の `paper.flow` をそのまま使える。`settings` に `japanese` を加えると全角約物を詰め、
段落の途中の行で和文の字間を調整する。`joint` を加えると改行と改ページを一緒に選ぶ。
各項目の既定値は `false` で、片方だけでも使える。

```sh
python3 -c 'import json
p = json.load(open("examples/yumark_paper.json"))
p["settings"].update(japanese=True, joint=True)
print(json.dumps(p))' > "$out/japanese.json"
"$out/debug/examples/typeset" --pdf "$FONT" "$out/japanese.json" "$out/japanese.pdf" < "$out/paper.flow"
```

等幅のプレビューでも二つの方法を比較できる。次の例では中央の段落を 3 行から
4 行へ伸ばし、前後に 2 行ずつ置くと、ページ数が 3 から 2 に減る。

```sh
"$out/debug/examples/typeset" 4 4 一二三四 一二三四五六 一二三四
"$out/debug/examples/typeset" --joint 4 4 一二三四 一二三四五六 一二三四
```

### 原稿で組版方針を指定する

[窓辺の猫](yumark_window.yu)では、見出しを `title`、本文を `str` として描く。
`policy` の `target:40` と `tail:16` が、末尾の短い行に対する目標と重みを指定する。
段落間の空きは行送りの 0.1〜0.5 倍で、標準は 0.25 倍である。
[紙面設定](yumark_window.json)は用紙、余白、文字サイズなどを指定する。

```sh
"$out/debug/yuami" run examples/yumark_window.yu --host native > "$out/window.flow"
"$out/debug/examples/typeset" --pdf "$FONT" examples/yumark_window.json "$out/window.pdf" < "$out/window.flow"
```

`tail` を 0 にしてもう一度原稿を実行すると、段落末の長さに対する費用を外して比較できる。
[重みの意味と見出しの制約](../spec/yumark.md#重みを指定する組版確定固定行高の選択肢)を参照。

## 行内の木を二つの形式に描く

[行内列の実験](yumark_inline_tree.yu) は通常の Yuami の関数と role で
[枝の描画](../spec/yumark.md#行内列の木と枝の描画確定)を試す。HTML 側は文字列、印刷側は整数で
描画結果を模擬する。引用式や組版エンジンは使わない。

```sh
target/debug/yuami check --types-full examples/yumark_inline_tree.yu
target/debug/yuami run examples/yumark_inline_tree.yu
```

`ready` の後で数式を作る `ask` が走る。HTML 側では `log`、`read` に続き、
右の枝の `(43|C)`、根の `(A|(43|C))` を記録し、最後に根の値を表示する。
印刷側では `ask` と `read` だけが走り、`1 + (42 + 1)` の結果が `44` になる。

## 局所の handler が残す行を調べる

```sh
target/debug/yuami check --types examples/effect-hygiene/02_local_sub_handler.yu
```

[局所の sub](effect-hygiene/02_local_sub_handler.yu) は同じ `sub::return` を
整数と文字列に使う。`use_int` は `int`、`use_str` は `str` となり、
`use_residual` には `() -> [note] int` が付く。最後の組にはこの関数自体が
入るため、`--print-roots` は `<closure>` と表示し、`note::tell` は起こらない。

[構造体に格納した関数](effect-hygiene/03_data_position_private_tail.yu) は
`tick` とそれ以外の行を持つ。`box.handle` は `tick::ping` を処理し、
残りの行と引数の関数の行を外へ返す。

```sh
target/debug/yuami check --types examples/effect-hygiene/03_data_position_private_tail.yu
```

```text
box.handle: box('e, 'a) -> ('a -> ['e1] 'a) -> ['e, 'e1] ()
```

## 呼び出し前に高階関数の型を調べる

`check --types` は `our` と `pub` の型を宣言順に表示する。
長い型の一部が `...` になったら、同じファイルを `check --types-full` に渡すと全文を読める。
一方、名前の後に `…` だけが出た場合は公開型を取得できていない。表示を切り替えても変わらない。

[高階関数の例](effect-hygiene/01_higher_order_inference.yu)の `apply`、`twice` と、
二つの関数を合成する `compose` の定義を渡す。

```sh
printf '%s\n' 'our apply f x = f x' 'our compose f g x = f (g x)' 'our twice f x = f (f x)' | target/debug/yuami check --types -
```

```text
apply: ('a -> ['e] 'b) -> 'a -> ['e] 'b
compose: ('a ['e] -> ['d] 'b) -> ('c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b
twice: (('a | 'b) ['e] -> ['e] 'b) -> 'a -> ['e] 'b
```

`apply` は `f` を受け取った時点では呼び出さない。`x` を受け取って
`f x` を実行したときに、`f` の行が結果に現れる。呼び出し元で見ると
元の行に戻るので、両方を同じ `['e]` で表示する。
例えば `f` の行が `[tick]` なら、`apply f 1` の行も `[tick]` になる。

`compose` では `g x` の行が `f` の計算引数にも現れる。`['d, 'e?]` の
`'e?` は、`f` の結果に届いた引数由来の出現の保護を解除する。
`'e` の出現が一つも届かない場合は `'d` だけが残る。捕捉済みの出現は復活しない。
`twice` は同じ `f` に初期値と一度目の
結果を渡すので、入力には両方の型が現れ、出力では同じ行の上界を一度だけ表示する。

同じ `compose` と `source` でも、計算引数がどの戻り値に届くかで結果が変わる。

```yuami
act ask:
    our get: () -> int
our compose f g x = f (g x)
my source x = ask::get()
my drop (a: [ask] _) = 1
my later (a: [ask] _) y = a
my strict x = 2
our ignored x = compose drop source x   // any -> int
our deferred x = compose later source x // any -> any -> [ask] int
our eager x = compose strict source x    // any -> [ask] int
```

`drop` は計算を実行しない。`later` は次の引数を受け取ったときに初めて実行する。
`strict` は通常の値引数を取るので、値を使わなくても引数の計算が先に実行される。
いずれの場合も、受け手自身の効果は引数の経路から独立に残る。

```yuami
our compose(f, g: _ -> [_] _, x: [_] _) = f g(x)
// ('a ['e] -> ['d] 'b) -> ('c ['r] -> ['e[_]] 'a) -> 'c ['r[_]] -> ['d] 'b
```

この形では `x` を計算のまま `g` に渡す。両方にある `'r` がその対応を示す。
`g` と `x` の `[_]` は全ての親を許可するので、[§7.3](../spec/07-display.md) の
規則で戻りは `['d]` になる。`g` が捕捉した操作は `f` に届かず、両方が通した操作は外に届く。

```yuami
act ask:
    our get: () -> int
my read x = ask::get()
my stop (a: [ask] _) = catch a: ask::get(), k -> 10
my compose f g x = f (g x)
my expose f (g: _ -> [ask] _) x = f (g x)
our hidden x = compose stop read x
our local x = expose stop read x
```

`hidden` は `any -> [ask] int`、`local` は `any -> int` になる。
前者では呼び出し元の要求が保護される。後者では `stop` が見える `get` を捕まえる。
同じ親の別の操作や、外側で保護された要求は残る。戻り行に注釈があれば、
再帰する組を解いてから一般化する前に、見えている親がその範囲に収まるか検査する。

[推論器](../crates/yu-core/src/effect/nominal/syntax/script/rows.rs)は通常の
関数を依存関係で分け、再帰する組の中では同じ変数を使う。後続の組からの
参照ごとに値型と行の変数を一緒に作り直す。局所の計算で得た関数とその別名は
一つの型と行を共有する。操作を捕捉する腕で継続を再開すると、元の計算の行が
再び結果に加わる。腕の中で呼ぶ関数を method の選択後に初めて特定できた場合は、
新しい依存辺を加えて再帰する組を求め直す。

[検査例](../crates/yu-core/tests/script_rows.rs)では、基本型と `()`、通常の関数適用、
条件分岐、局所束縛、親の型引数を直接使う操作、guard やレコードパターンを持つ腕を扱う。
高階引数には `_ -> [ask] _` のような親の列挙や `[_]` の許可を書ける。
計算引数の例では C 形式、空白区切り、パイプ、部分適用を検査する。部分適用で
返る関数の引数が一つの計算引数にたどれるとき、その行と許可を引き継ぐ。
異なる契約の関数を分岐で選ぶ場合には、同じ精度を保証しない。
再帰する組の中では、同じ計算引数を同じ許可と可視範囲で渡し直す場合に、
実行器が既存の呼び出し先を再利用できる。再帰ごとに新しい計算を組み立てる場合には制限がある。

算術の role は [std::num](../lib/std/num.yu) で宣言する。次の例では
二回の再開が返す値に同じ `Add` が必要になる。

```yuami
act ask:
    our get: () -> int
our h(x: [ask] _) = catch x:
    ask::get(), k -> k 10 + k 20
    v -> v
our ratio x y = x.div y
our twice x = x + x
```

| 関数 | 呼び出す前の公開型 |
| --- | --- |
| `h` | `'a ['r[ask]] -> ['r] 'a where 'a: Add` |
| `ratio` | `'a -> 'a -> 'b where 'a: Div(out = 'b)` |
| `twice` | `'a -> 'a where 'a: Add` |

`h (ask::get() + 3)` は `13 + 23` を計算する。再開後の `ask` は外側に
届きうるため、結果の行には入力の行全体が残る。
`ratio 1 2` は `rat`、`ratio 1 2.0` は `float` になる。
[検査例](../crates/yu-core/tests/script_rows/arithmetic.rs)では、`+` と
`.add` の両方について、数値、文字列、リストへの具体化を扱う。
標準の四則演算の実行には既存の命令を使う。任意のユーザー定義の
`impl Add` などを同じ経路で選択する機能は未対応。

タプルと匿名レコードでは、要素ごとに関数の潜在行を保持する。

```yuami
our call r x = r.run x
our pair ((f,g)) x = f (g x)
```

`call` の型は `{run: 'a -> ['e] 'b} -> 'a -> ['e] 'b` となる。
別の field にある関数は呼ばれない。レコードを組み立てる式の effect は、
同名の先行 field に隠れる場合も含めて、その場で発生する。
`pair` は `('a ['e] -> ['d] 'b, 'c -> ['e] 'a) -> 'c -> ['d, 'e?] 'b` となる。
二つの関数を別々に渡す `compose` と同じ行の対応を持つ。

[構造型の検査例](../crates/yu-core/tests/script_rows/products.rs)では、必須 field の
分解、既知の長さのタプルの射影、分岐のすべての経路で保証できる field を扱う。
再帰呼び出しでは同じ形のレコードやタプルの値を入れ替えられる。
中の関数を再利用できるのは、捕捉した環境と許可が変わらない場合に限る。

省略可能な field の[既定値と名前つき引数](../crates/yu-core/tests/script_rows/defaults.rs)
では、関数の型に既定値の型と effect を含める。

```yuami
act ask:
    our get: () -> int
our pick {x=ask::get()} y = x
our relay r y = pick r y
our missing () = relay(2)
our explicit () = relay(2, x=true)
```

`pick` は `{x?: 'a} -> [ask] any -> ('a | int)` となる。
`pick {}` で部分適用した時点で既定値を評価するので、`ask` は最初の矢印に付く。
一方、`relay` は `y` まで受け取ってから `pick` を呼ぶ。
`missing` は `() -> [ask] int`、`explicit` は `() -> [ask] int | bool` となる。
`explicit()` は `true` を返し、`get` は呼ばない。同じ矢印型の関数は本体で
`get` を呼ぶこともできるので、引数を明示しただけでは静的な行を狭めない。
先頭の位置引数がレコードかどうか、同じ再帰グループ内の制約でも決まらないときは、
空のレコードを補うかどうかの判定を保留する。

`my f g = g(2)` は `(int -> ['e] 'a) -> ['e] 'a` となる。
`pick(2)` には空のレコードを補えるが、`f pick` は引数の型が合わない。
`f (pick {})` なら関数を渡す前に一度、`f (\x -> pick({}, x))` なら
渡した関数を呼ぶたびに既定値を評価する。
[高階の呼び出しのテスト](../crates/yu-core/tests/script_rows/joined_callbacks.rs)と
[矢印から保証できる上界の証明](../lean/Fresh/ScriptCallContract.lean)を参照。

型がまだ分からないレコードも[展開](../crates/yu-core/tests/script_rows/spreads.rs)できる。

```yuami
our with_port r = {..r, port: 8080}
our supplied () = (with_port {port: true,}).port
our missing () = (with_port {}).port
our extra () = (with_port {other: "ok",}).other
```

`with_port` の型は `{port?: 'a, ..} -> {port: ('a | int), ..}` となる。
先に書いた field が優先されるため、`supplied` は `() -> bool`、
`missing` は `() -> int` となる。残りの field も引き継ぎ、`extra` は `() -> str` となる。
レコードを組み立てるときには、隠れる field の式も評価する。
関数を格納して呼び出すときは、選んだ関数の潜在行だけを使う。

一つのレコード式に書ける展開は 1 個まで。
`{..a, ..b}` や `{..a, ..b, x: 1}` は 2 個目の `..` で構文エラーになる。
入れ子のレコードでは、それぞれの式に展開を 1 個書ける。
例えば `{..a, x: ({..b, x: 1}).x}` では、結果の `x` は `a.x`、`b.x`、`1` の順に優先される。
内側の式は `a` に `x` がある場合も評価する。

既定値自体がレコードでも、同名の field が持つ値は別の型でよい。

```yuami
our merge r s = {..r, child: {..s}}
our read r s = (merge r s).child.x
our overridden () = (merge {child: true,} {}).child
```

`merge` の型は `{child?: 'a, ..} -> {..} -> {child: ('a | {..}), ..}` で、
`overridden` は `() -> bool` となる。`read` では、どちらが選ばれても
`x` が読めなければならない。そこで `r` は `child` がある場合に限って
その中に `x` を必要とし、`s` には必ず `x` が要る。この要求は
`read` を一般化した後も残る。[型の分解](../lean/Fresh/ScriptRecordDefault.lean)を参照。
引数のパターン `{child = {x: ask::get(),}}` でも同じ型の分解を使う。
この場合、既定値の `ask::get()` を実行するのは `child` がないときだけである。

同じ値を優先しても、式とパターンでは評価する範囲が異なる。

```yuami
act ask:
    our get: () -> int
our get {width=ask::get()} = width
our make r = {..r, width:ask::get()}
our p () = get {width:7,}
our q () = (make {width:7,}).width
p()
catch q(): ask::get(), k -> 99
catch q(): ask::get(), k -> k 99
```

`p` と `q` はともに `() -> [ask] int` となる。
`p()` は既定値を評価せず `7` を返す。
`q()` はレコードの構築中に `ask::get()` を呼ぶ。
最初の `catch` では腕が継続を再開せず `99` を返す。
最後の `catch` では `99` で再開する。構築を終えると先に渡した `width` が
残るため、結果は `7` になる。
[既定値の行の証明](../lean/Fresh/ScriptPatternDefaults.lean)を参照。

依存関係を調べるとき、`{run: f,}` で読む名前は `f`、`{run,}` では `run` である。
引数や分割代入の `{run, child = {z: run,}}` では、既定値は先に束縛した
`run` を読む。同名の関数と誤って再帰グループを作ると、利用側の制約で
公開型が狭くなる。[名前と既定値のテスト](../crates/yu-core/tests/script_rows/dependencies.rs)
でこの違いを検査している。

省略可能な field は引数に直接注釈できる。

```yuami
our pick (r: {width?: int}) = case r:
    {width} -> width
    {} -> 0
pick {}
pick {width: 3,}
```

`width` がなければ次の腕に進むため、結果は順に `0`、`3` となる。
`pick {width: true,}` は型検査で拒否する。
[`case` と `catch` の網羅性](../crates/yu-core/tests/script_rows/coverage.rs)では、
既定値や guard を持つ腕についても、field がない場合を別に検査する。

任意の構造型の union、任意の再帰型、保護が増え続ける再帰も未対応。
表示できる型がない場合は `…` を出す。
この場合、スクリプトを実行できても、その宣言の一般的な型が求まったとは限らない。

## effect 行による method の選択

標準 prelude は [nondet](../lib/std/control/nondet.yu) を開く。
`(each [1, 2, 3] + each [4, 5, 6]).list` では、二つの `each` が使う
`branch` と `reject` の親は同じなので、`nondet::list` が一つに決まる。
結果は `[5, 6, 7, 6, 7, 8, 7, 8, 9]` となる。重複を残し、左の選択を先に固定する。
分岐で継続を二度再開する順序、失敗時の空リスト、成功時の単一要素リストは
すべて Yuami の handler 本体で定める。

入力がまだ決まっていない関数でも、`each` の `for` が要求する
[`Fold` と要素型の関係](../spec/03c-control.md)を型に残す。

```yuami
our pick xs = each xs
// 'a -> [nondet] 'b where 'a: Fold(item = 'b)
our results xs = (each xs).list
// 'a -> list 'b where 'a: Fold(item = 'b)
our gather (xs:[nondet] _) = (each xs).list
// 'a [nondet, 'r] -> ['r] list 'b where 'a: Fold(item = 'b)
our from_range n = results (1..<n)
// int -> list int
our from_list () = results [3,1,3]
// () -> list int
from_range 4
from_list()
```

`results` は走査中の二択と失敗を捕捉する。`gather` では、引数を評価する
間に発生した要求のうち、見える `nondet` も捕捉する。保護された出現は
`'r` に残る。[型と実行のテスト](../crates/yu-core/tests/script_rows/each.rs)
では、同じ関数をリストと整数範囲に適用し、共有する型変数を持つ複数の
`Fold` の要素型も照合する。

標準 prelude は [`std::data::fold`](../lib/std/data/fold.yu) の role を開く。
`.fold` と `for` は同じ実装を選ぶ。次の例では右、左、右の順に要素を渡す。

```yuami
struct duo 'a { left: 'a, right: 'a } with:
    impl Fold:
        type item = 'a
        our p.fold z f = f (f (f z p.right) p.left) p.right

my p = duo {left:1,right:2}
say: p.fold 0 (\s x -> s*10+x)    // 212
say: (each p).list                // [2, 1, 2]
say: p.map: \x -> x*10            // [20, 10, 20]
say: (0..<3).map: \i -> i*i       // [0, 1, 4]
```

`xs.map f` は `fold` の走査順で `f` を呼び、結果をリストで返す。
空の区間なら `f` を呼ばずに `[]` を返す。

`our reduce xs z f = xs.fold z f` の公開型は
`'a -> 'b -> (('b | 'c) -> ['e] 'd -> ['e1] 'c) -> ['e, 'e1] ('b | 'c) where 'a: Fold(item = 'd)`。
空の走査では初期値を返す。次の反復には初期値か前回の結果を渡すため、
累積値は `'b | 'c` になる。`xs.fold z` は部分適用であり、`f` を渡した段階で
`f s` と `(f s) x` の両方の行が現れる。[再開のテスト](../crates/yu-core/tests/script_rows/fold.rs)
ではどちらの段階で分岐しても、分岐ごとの累積値を復元することを確認している。

リストと整数範囲はループにコンパイルする。構造体の `impl Fold` は、初期値を
そのまま返すか、上の例のようにフィールドを順に渡す形を扱う。構造体の外で
`impl Fold (duo 'a): …` とも書ける。公開型の要素型を推論できるのは
型引数のない構造体で要素が基本型の場合と、型引数が一つでそれが要素型の場合。
旧版の `find` や `contains` などの既定メソッドの移植は残っている。

[`std::control::flow`](../lib/std/control/flow.yu) の `loop::for_in` は
`xs.fold` に渡す関数で `next` と `redo` を処理し、走査の外側で `last` を受ける。
次の例では最初の要素を4回やり直し、4番目の要素で走査を終える。
最後の `$count` はラムダの外で読み、結果は `8` になる。

```yuami
my go () =
    my $count = 0
    loop::for_in (1..5): \x ->
        &count += 1
        if $count < 5: redo
        if x == 2: next
        if x == 4: last
    $count
go()
```

`our visit xs (f: _ -> [loop] _) = loop::for_in xs f` の公開型は
`'a -> ('b -> ['e[loop]] any) -> ['e] () where 'a: Fold(item = 'b)` になる。
`f` の許可を省くと、呼び出し元から渡された `last` は保護されて外側に届く。
[行と実行のテスト](../crates/yu-core/tests/script_rows/loops.rs)は、
`for x in xs: f x` でも両方の経路を検査する。
制御操作を使わない場合と label 付きの `for` には直接のループ命令を使う。

[ツアー](showcase.yu)では `(a, b, c)` のリストを得る。スカラーの組の
リストは列ごとに持つため、収集した後でも添字でタプルを取り出したり、
`for (a,b,c) in xs: …` で分割したりできる。

通常のスクリプトでは、`act` にある単引数の `list(x: [nondet] _) = catch x: …`
の形と、後述する `once` のように継続を保存する形を扱う。
値の field や method、role の後に、処理済みの要求と保護された要求を
除いた行で親を選ぶ。同名の候補が複数の親に残れば、`p::run(expr)` のように
呼ぶ側で明示する。再帰中の呼び出し辺自体が未確定なときの選択には制限がある。

## guard を持つ handler の型

```yuami
act ask:
    our choose: bool -> int
act log:
    our guard: bool -> bool
our partial x = catch ask::choose x:
    ask::choose true, k -> 1
our decide x = catch ask::choose x:
    ask::choose b, k if log::guard b -> 5
    ask::choose _, k -> 6
our shallow x = catch ask::choose x:
    ask::choose true, k -> k 7
    ask::choose _, k -> 8
catch decide false: log::guard _, k -> k true + k false
```

末尾の呼び出しを取り除いても、`check --types` で次の公開型を得る。

```text
partial: bool -> [ask] int
decide: bool -> [log] int
shallow: bool -> [ask] int
```

`partial` は `false` を転送する。`decide` は二つ目の腕で残りの
`choose` を捕まえる。guard の `log` は外に届く。最後の式はこの guard を
二度再開し、最初の腕の 5 と次の腕の 6 を足して 11 を返す。
`shallow` の裸の `k` は同じ handler を設置し直さない。
再開する計算の元の行を上界に含めるので、ここでは `[ask]` が残る。

通常終了の腕では `case` と同様に複数の腕で網羅性を調べる。
操作を行から除くには、同じ操作に guard のない反駁不能な腕が必要になる。
`true` と `false` を別々の操作の腕に書いた場合も、行にはその操作を残す。
呼び出し元から保護された要求は、内側の guard を評価せずに外へ転送する。
行の上界には実行されない guard の効果も含みうる。

再帰する handler では、腕からの呼び出しを同じ再帰グループの計算引数と戻り値に結ぶ。

```yuami
act ask:
    our get: () -> int
our once (x:[ask] _) = catch x:
    ask::get(), k -> k 7
our loop (x:[ask] _) = catch x:
    ask::get(), k -> loop (k 7)
our a () = once (ask::get() + ask::get())
our b () = loop (ask::get() + ask::get())
catch a(): ask::get(), k -> k 2
b()
```

`once` の型は `'a ['r[ask]] -> ['r] 'a`、`loop` の型は `'a [ask, 'r] -> ['r] 'a`。
後者の `'r` は捕捉後の残りの行である。`a` は `() -> [ask] int` で、二度目の
`get` が外側に届くので結果は `9` になる。`b` は `() -> int` で、掛け直した
`loop` が二度目も受け取り `14` になる。どちらも保護された `get` は転送する。

同じ区別は、再開した二つの計算の結果を連結する handler にも適用する。
次の三つは呼び出し例がなくても型が決まる。

```yuami
act nd:
    our branch: () -> bool
    our reject: () -> never
our collect(x: [nd] _) = catch x:
    nd::branch(), k -> collect(k true) + collect(k false)
    nd::reject(), _ -> []
    v -> [v]
// 'a [nd, 'r] -> ['r] list 'a
our gather (x:[nondet] _) = nondet::list x
our dot (x:[nondet] _) = x.list
// いずれも 'a [nondet, 'r] -> ['r] list 'a
```

`[nd, 'r]` は、入力行から見える `nd` の操作を除いた行が `'r` になるという
[§7.3 の略記](../spec/07-display.md)。`collect 4` も使える。
`collect (if nd::branch(): 1 else: 2)` の結果は `[1, 2]` で、残りの行は空になる。
外から保護された `nd` や別の親の操作は残る。親の一部の操作しか捕捉しない
場合は、型スキームに操作別の情報を保持し、公開型には許可を表示する。

[テスト](../crates/yu-core/tests/script_rows/lists.rs)は関数が返した handler の
呼び出しも含む。[Lean の証明](../lean/Fresh/ScriptListFlow.lean)は二択と失敗の
制約表から残りの行とリストの要素型を求め、実行に結び付ける。
この推論では、連結にリストの根拠が必要になる。`collect` では通常終了の腕に
`[v]` がある。単独の `x + y` からリストを仮定することはない。

[テスト](../crates/yu-core/tests/script_rows/clauses.rs)では、第一級の handler、
effect method、組と必須フィールドのレコードを渡す操作も扱う。
[Lean の実行例](../lean/Fresh/ScriptClauseExamples.lean)も guard を二度再開する。
[推論と実行を結ぶ定理](../lean/Fresh/ScriptClauseProgram.lean)の前提と範囲は
[証明の一覧](../lean/Fresh/Coverage.md)を参照。

### 操作の引数と通常終了のレコードパターン

```yuami
act q:
    our take: {flag: bool, opt?: int} -> int
act log:
    our emit: () -> int
our test r = catch q::take r:
    q::take {flag:true, opt=log::emit()}, k -> opt
    q::take _, k -> 99
catch (test {flag:false,}): log::emit(), k -> 0
catch (test {flag:true,}): log::emit(), k -> k 2 + k 3
catch (test {flag:true,opt:7}): log::emit(), k -> 0
```

`test` の公開型は `{flag: bool, opt?: int} -> [log] int`。
最初の呼び出しは `flag` が合わず、既定値を評価せずに 99 を返す。
二番目は `opt` が欠けている。外側が既定値の要求を 2 と 3 で再開し、和は 5 となる。
最後は送信した 7 をそのまま使う。二番目の操作の腕を除くと、照合が外れた
要求が継続とともに外へ渡るため、行には `q` も残る。

`case` と `catch` の通常終了の腕も同じ順に照合する。
`our pick r = case r: {n} -> n, _ -> 2` は `{n?: 'a} -> ('a | int)`。
既定値のない `{n}` では、`n` がなければ次の腕へ進む。
既定値はそれより左で束縛した値を参照できる。必須と宣言したフィールドに
既定値を付けると型エラーになる。

通常終了の網羅性では、フィールドがない場合も一つの入力として調べる。

```yuami
our pick r = catch r:
    {a:true = true} -> 1
    {a:false} -> 0
pick {}
pick {a:false,}
```

`pick` の型は `{a?: bool} -> int`。空レコードでは最初の腕が既定値で成功して
1 を返す。`a` が `false` なら二つ目の腕が 0 を返す。
二腕を `{a:true = false}` と `{a:false = true}` に替えると、空レコードで
両方とも外れるため、呼び出しがなくても網羅性エラーになる。
`case` も同じ検査を使う。guard は網羅性の根拠にならない。

既定値にはレコードや組も書ける。親があればその中の値を調べる。
親がなければ、各腕は自分の既定値を使い、兄弟のフィールドは元の入力から読む。

```yuami
act q:
    our ask: () -> int
our pick r = catch r:
    {child:{flag:true,n} = {flag:true,n:q::ask()}} -> n
    {child:{flag:false,n}} -> n
catch (pick {}): q::ask(), k -> k 2 + k 3
catch (pick {child:{flag:false,n:7},}): q::ask(), k -> 0
```

`pick` の型は `{child?: {flag: bool, n: 'a}} -> [q] ('a | int)`。
空レコードでは最初の腕が `flag:true` を作る。`n` を求める要求を外側で
2 と 3 で再開すると、和は 5 になる。二番目の呼び出しでは既定値を評価せず、
渡した 7 が返る。網羅性検査は真偽値と整数のリテラルを読み、計算が残る
位置はどの値でも成功するか調べる。別々の腕に同じ要求を書いても、
再開値が同じとは限らない。

入力の型が未確定なら、全ての腕が既定値なしで読むフィールドだけを必須にする。
例えば次の `pick` は `{x?: 'a, y?: 'b} -> ('a | 'b | int)` になる。

```yuami
our pick r = case r:
    {x} -> x
    {y} -> y
    {} -> 0
pick {x:1,}
pick {y:2,}
pick {}
```

結果は順に 1、2、0。最後の腕がなければ、両方のフィールドが欠けた入力で
外れるため、呼び出しがなくても網羅性エラーになる。`x` の存在だけを調べて
値を使わない腕では `{x:_}` と書く。入れ子でも同じ規則を使う。
一腕しかない `{child:{flag} = d}` では、渡された `child` と既定値 `d` の
両方に `flag` を要求する。[境界例](../crates/yu-core/tests/script_rows/presence.rs)を参照。

操作の腕は一腕ずつ検査する。`{child?: {flag: bool}}` を受け取る操作に
guard なしの `{child:{flag} = {flag:true,}}` があれば、親があってもなくても
成功する。`flag` まで省略可能な宣言なら、`{child:{},}` はこの腕に合わず、
他に捕捉する腕がなければ元の要求と継続が外へ渡る。
一腕の中の `flag:(true | false)` は全ての真偽値を覆う。`flag:true` と
`flag:false` を別々の操作の腕に書いた場合は、操作を行に残す。
[境界例](../crates/yu-core/tests/script_rows/product_defaults.rs)と
[Lean での通常終了と操作の検査](../lean/Fresh/ScriptProductOperation.lean)を参照。

単一ファイルで既定値が後ろの宣言を参照するときは、保留した関数とその呼び出し元を
初期化の後でまとめて再検査する。例えば `our pick r = case r: {x=later} -> x` の
後ろに `my later = 22` があれば、`pick` の公開型は `{x?: 'a} -> ('a | int)`。
この例で `later` の宣言を省くと、`pick` が未使用でも参照位置でエラーになる。
初期化を行う順序は変えない。[依存関係のテスト](../crates/yu-core/tests/script_rows/dependencies.rs)を参照。

操作のレコード引数はフィールドごとに存在を保存する。操作の引数にも通常終了の
値にも、レコードと組を入れ子にできる。操作の引数で行推論が扱う末端の型は
スカラーと unit に限る。
[CLI のテスト](../crates/yu-core/tests/script_rows/fields.rs) と
[Lean の実行例](../lean/Fresh/ScriptFieldExamples.lean)で上の三つの結果を検査する。
[Lean の定理](../lean/Fresh/ScriptFieldHandler.lean)は型の付いた式から
既定値・guard・腕・再開の行を集め、実行で外に出る要求をその推論結果で抑える。

```yuami
act q:
    our take: {child?: {x?: int}} -> int
act ask:
    our get: () -> int
our pick b = catch (if b: q::take {child:{},} else: q::take {}):
    q::take {child:{x=ask::get()}}, k -> x
    q::take _, k -> 31
catch (pick false): ask::get(), k -> 0
catch (pick true): ask::get(), k -> k 2 + k 4
```

`pick` は `bool -> [ask] int`。親の `child` がなければ二番目の腕が 31 を返す。
親があって `x` がなければ既定値の要求が出て、外側で二度再開した和の 6 を返す。
宣言を `{child?: {x: int}}` とすると、`{}` は渡せるが `{child:{},}` は渡せない。
この場合は `x` への既定値も書けない。
[入れ子のテスト](../crates/yu-core/tests/script_rows/nested.rs)と
[Lean の定理と実行例](../lean/Fresh/ScriptNestedFields.lean)を参照。

```yuami
act q:
    our take: {child?: {x?:int}} -> int
our test r = catch q::take r:
    q::take {child:{x}}, k -> k x + k x
    q::take _, k -> 50
catch (test {}): q::take _, k -> 0
catch (test {child:{x:3,},}): q::take _, k -> 0
```

公開型は `{child?: {x?: int}} -> [q] int`、結果は順に 50 と 6 になる。
この例の実行で外へ要求が出ることはない。裸の再開は元の計算の行を取り込むため、
推論した上界には `q` が残る。両項の型が分かれば、数値演算の結果には両項の型の
合流を使い、除算ではさらに `rat` を含める。文字列同士の `+` は連結となる。
両項の型が未知の `x + y` から一般の role 制約を推論する処理は含まない。
[算術式のテスト](../crates/yu-core/tests/script_rows/arithmetic.rs) と
[再開の定理](../lean/Fresh/ScriptResumeJoin.lean)を参照。

## ユーザー定義の shallow handler

```sh
target/debug/yuami run web/playground/examples/yulang2-effects.yu
{ cat web/playground/examples/repeated-choice.yu; printf '\nmain\n'; } | target/debug/yuami run --print-roots -
```

前者は `42` を表示する。後者では同じ継続を `true`、`false` の順に再開し、
変数 `main` を最後に読み出すと `23` になる。次の例は二つの要求にそれぞれ
`1` と `2` を返す全経路をたどり、`11 + 12 + 21 + 22` の合計 `66` を表示する。

```yuami
act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> h (k 1) + h (k 2)
say (h (ask::get() * 10 + ask::get()))
```

裸の `k 1` では、再開した部分での次の要求が外へ渡る。上の `h (k 1)` は明示的に
同じ handler を設置し直す。いずれも既存のスクリプト用 VM で実行し、前半の
入出力をやり直さない。捕捉した計算のローカル領域は再開ごとに復元し、外側の
参照への書き込みは残す。操作の各 arm が分岐を含まず、ローカル領域を変更せず、
再開が末尾での巻き直しに限られる場合、VM はその領域の保存と復元を省く。
操作の guard が偽なら次の arm を試し、一致する arm が
なければ元の引数と継続を外へ転送する。実行例と拒否例は
[script_handlers.rs](../crates/yu-core/tests/script_handlers.rs) にある。

`h (k e)` では、応答 `e` の評価を始める前に `h` を設置する。
次の例で `next_value` が受け取る継続 `j` には、`k` に応答を渡して
元の足し算を続けるところまでが含まれる。

```yuami
act ask:
    our get: () -> int
    our next_value: () -> int
our h (x:[ask] _) = catch x:
    ask::get(), k -> h (k (ask::next_value()))
    ask::next_value(), j -> h (j 7)
h (ask::get() + ask::get())
```

`h` の型は `'a [ask, 'r] -> ['r] 'a` で、二度とも `7` が返り、和は `14` になる。
二つ目の腕を `j 7` に変えると、最初の `get` に応答した後の `get` は外へ出る。
末尾の式を `catch h (ask::get() + ask::get()): ask::get(), k -> k 100`
に変えると `107` が得られる。

高階引数 `f: int -> [ask] int` を呼んだときは、呼び出し先の handler に
`ask` の要求だけを見せる。行を省くと呼び出し元の要求を保護し、`[_]` なら
全ての親を許す。別の関数に転送するときは、すでに通った境界の許可も必要になる。

[ログを集める例](10_effect_handler.yu)は旧版のソースをそのまま使う。
`listen(x: [_] _, log: str)` は `x` だけを捕捉し、`log` は値として受け取る。
`out::say o, k -> listen(k (), log + o + "\n")` でログを更新し、
正常終了時に計算結果とログの組を返す。`--print-roots` で
`(9, "3\n6\n")` を確認できる。この例で定義した `out` は標準の console
とは独立している。捕捉した文字列は標準出力には書き込まれない。

標準の `say` が送る `out::write` も捕捉できる。次の例の `log` の型は
`'a -> [out] () where 'a: Display`、`main` の型は `() -> str` になる。
`main ()` は改行を含む文字列 `"42\n"` を返し、標準出力には何も書かない。

```yuami
our log x=say x
my listen (a:[out] _) = catch a:
    out::write s,k -> s
    _ -> ""
our main ()=listen (log 42)
main ()
```

`out::write s,k -> k ()` で再開すると、次の書き込みはこの腕の外へ届く。
[標準出力のテスト](../crates/yu-core/tests/script_rows/console.rs)では
同じ継続を二度呼ぶ場合と、handler を巻き直す場合の出力と行を比較する。

この経路では、直接の `catch` と引数を直接捕捉する関数を扱う。
計算引数の前後に状態を渡せる。状態にはスカラー、スカラーのリスト、
コールバック、それらのタプルを使える。再設置の直前に引数をすべて退避するので、
状態の入れ替えや同じ継続の複数回の再開にも対応する。計算引数が最後なら
`h(n, action)` と `action | h n` は同じ呼び出しになる。計算引数が先頭にある
`my start = add_and_say() | listen` では、`start ""` を呼ぶまで
`add_and_say()` を実行しない。
[状態引数のテスト](../crates/yu-core/tests/script_handler_state.rs)には
部分適用、要求の転送、再設置の例がある。

次の例では `get` に応答するたびに、二つの関数を捕捉した値ごと入れ替える。
最初の `run` は順に `5+1` と `5+2` で再開する。式全体の値は `(607, 809)` になる。

```yuami
act ask:
    our get: () -> int
my h(f,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f 5))
our run a b=h((\x -> x+a),(\x -> x+b),ask::get()*100+ask::get())
(run 1 2, run 3 4)
```

`h` が `x` の `ask` を捕捉できても、`f` の呼び出しで生じる `ask` は外へ転送する。
`f` と `g` を両方とも `int -> [ask] int` と注釈すると、外側で保護された要求を
除いて捕捉できる。片方だけに許可を付けた場合、関数がどちらの引数を通ったかで
その後の捕捉が変わる。

```yuami
act ask:
    our get: () -> int
    our more: () -> int
my left ()=ask::more()+1
my right ()=ask::more()+2
our h(f: () -> [ask] int,g,x:[ask] _)=catch x:
    ask::get(), k -> h(g,f,k (f ()))
    ask::more(), j -> h(f,g,j 7)
our run ()=h(left,right,ask::get()*10000+ask::get()*100+ask::get())
my outer (x:[ask] _)=catch x: ask::more(),j -> outer (j 42)
outer (run ())
```

最初の `left` には `f` の許可があるので `h` が `more` に応答し、`7+1` を返す。
次の `right` は無注釈の `g` から来たので `outer` が応答し、`42+2` を返す。
三回目の `left` も一度 `g` を通っているので `42+1` を返す。結果は `84443`、
`run` の型は `() -> [ask] int` となる。
[引数経路のテスト](../crates/yu-core/tests/script_rows/callback_routes.rs)では、
複数の親のうち一つだけを隠す場合や、同じ継続を二度再開する場合も検査する。

再設置のたびに、現在の関数とほかの引数を捕捉した新しいラムダも渡せる。
次の例では、応答に使うのは現在の `f` で、新しい関数が使われるのは次の要求からとなる。

```yuami
act ask:
    our get: () -> int
my one ()=1
our h(f,n:int,x:[ask] _)=catch x:
    ask::get(), k -> h((\_ -> f () + n),n+1,k (f ()))
our run n=h(one,n,ask::get()*10000+ask::get()*100+ask::get())
run 4
```

三つの応答は `1`、`1+4`、`1+4+5` となり、結果は `10510` になる。
前の関数を呼んだ後の加算は VM の呼び出しフレームに残る。
[再設置のテスト](../crates/yu-core/tests/script_rows/fresh_callbacks.rs)では、
通常終了の腕で初めて関数を呼ぶ場合と、二つの再開で別々の関数を作る場合も扱う。

新しいラムダも §5.5 の許可に従う。例えば上の加算を `f () + ask::more()` とし、
`h` の別の腕で `more` に応答しても、無注釈の `f` からの要求は外へ届く。
`f: () -> [ask] int` を指定すると再設置先で捕捉できる。
旧版の軽量 Wasm では無注釈でも再設置先が捕捉する点が異なる。

操作の引数や、腕の中で計算した値も保存できる。次の例の `n` は要求ごとに
異なる。最後の要求を処理した後で通常終了の腕から `f` を呼ぶと、最初の
関数が返す `1` に、受け取った `4`、`5`、`6` が順に付く。

```yuami
act feed:
    our push: int -> int
my one ()=1
our h(f,x:[feed] _)=catch x:
    feed::push n, k -> h((\_ -> f () * 10 + n),k (f ()))
    v -> (v, f ())
our run n=h(one,feed::push(n)*10000+feed::push(n+1)*100+feed::push(n+2))
run 4
```

結果は `(11545, 1456)` となる。応答には一つ前の関数を使うため、三回の
応答は `1`、`14`、`145` となる。[操作の引数のテスト](../crates/yu-core/tests/script_rows/payload_callbacks.rs)
では、タプルやレコードの分割、既定値の計算を二通りに再開する場合も検査する。
腕の継続や局所関数を直接捕捉して再設置する場合、異なる型への変換を
繰り返す関数の受け渡しは一般には扱えない。

腕が再設置の結果をそのまま返す場合、関数とその捕捉した値も呼び出し元に渡せる。
次の例では一度目の `get` を `19`、二度目を `20` で再開する。返された関数に
最後の引数 `3` を渡すと `42` になる。

```yuami
act ask:
    our get: () -> int
my h(n:int,a:[ask] _) = catch a: ask::get(), k -> h(n+1,k n)
h(19,({my x=ask::get(); my y=ask::get(); \v -> x+y+v}),3)
```

再設置が返した関数を同じ腕の中で呼ぶこともできる。次の例では、
二度の再開で `n = 8` になる。内側の腕は `f 7` で `15` を得て
`\x -> 15+x` を返す。外側の腕がこれを `7` に適用し、最後に呼び出し元が
`3` を渡すため、結果は `25` になる。

```yuami
act ask:
    our get: () -> int
my h (a:[ask] _) = catch a:
    ask::get(), k -> {my f=h(k 4); my n=f 7; \x -> n+x}
our run ()=h(({my n=ask::get()+ask::get(); \x -> n+x}),3)
run()
```

関数の生成位置が腕の処理中に増える場合、腕内の呼び出しでは
スカラー、スカラーのリスト、unit を共通の戻り先で受け取れる。
返す関数が `\x -> f x + 1` のように再設置の結果を捕捉して、後からそれを
呼び出すこともできる。上の例の `get` の腕を次のように替えると、結果は
`(4 + 4) + 3 + 1 + 1 = 13` になる。

```yuami
    ask::get(), k -> {my f=h(k 4); \x -> f x + 1}
```

この再帰呼び出しでは関数と引数を実行時に渡す。引数には評価済みのスカラー、
スカラーのリスト、unit が使える。再帰の途中で捕捉の許可が変わる場合や、
計算引数を再び選択する必要がある場合には対応していない。
[継続のテスト](../crates/yu-core/tests/script_escape.rs)では、異なる生成位置の
関数を選ぶ例と、呼び出し時の要求を外側で捕捉する例も扱う。

[浅い handler のテスト](../crates/yu-core/tests/script_handlers.rs)では、
`ask::get(), next -> h (next 1)` のように継続に `next` と名付けても、
その束縛を使って `h` を設置し直す。`h ((k) 1)` や `h {k 1}` も同じ扱いになる。
再開した後に計算を続ける `h (k 1 + 2)` も、引数の計算全体を包む。

```yuami
act ask:
    our get: () -> int
our h (a:[ask] _) = catch a:
    ask::get(), k -> h (k 1 + 2)
    x -> x * 10
h (ask::get() + ask::get())
```

二つの `get` にそれぞれ 1 を返し、通常の値が戻ってから保留していた
`+ 2` を二回適用する。最後に通常終了の腕が一度だけ 6 を受け取り、60 を返す。
途中で継続を破棄した場合、その継続の先にある計算も破棄する。
外に転送した要求を複数回再開すると、各回で保留した計算を使える。

現在この形で扱うのは単引数の handler と、継続の呼び出しを一つだけ含む
スカラーの加算・減算・乗算である。再開に渡す値は別の操作を要求してもよい。
同じ式で複数の再開結果を使う場合は、`h (k 1 + 2) + h (k 3 * 4)` のように
それぞれを包める。`h (k 1 + k 3)` や、継続を使わずに `h 1` と再帰する形には
未対応で、同じ呼び出し位置で同じ腕の生成を繰り返すと `Unsupported` を返す。

計算引数を先に渡すと、handler 本体の行は最後の矢印に現れる。
次の `h` は `'a [ask, 'r] -> int -> ['r] ('a, int)` と推論される。

```yuami
act ask:
    our get: () -> int
our h(x: [ask] _, n: int) = catch x:
    ask::get(), k -> h(k n, n+1)
    v -> (v,n)
my start = h (ask::get() + ask::get())
start 4
```

`start 4` は二回の要求に順に `4`、`5` と答え、`(9, 6)` を返す。
腕を `k n` だけにすると、二回目の要求が外へ届くため、計算引数の表示は
`'a ['r[ask]]` になる。保護された要求と状態引数の評価で生じた要求も
[別々に検査する](../crates/yu-core/tests/script_rows/state.rs)。

[最初の解](06_undet_once.yu)では、上限のない三つの範囲から
`once` で `opt::just (3, 4, 5)` を得る。[同じ探索をメソッドで書いた例](playground/nondet-queue.yu)
では `.once.say` が `just (3, 4, 5)` と表示する。解を使い切れば `opt::nil` になる。
[探索順の定義](../lib/std/control/nondet.yu)は、分岐で継続をリストの末尾に足し、
まず `true` で再開する。失敗したら、先頭の継続を `false` で再開する。
失敗せずに分岐し続ける計算では、待機中の継続に移らない。

現在このリストを使えるのは、空リストから始める `with` のローカル handler で、
一つの operation の継続を `queue + [k]` で追加し、別の腕の末尾の `case` で
`[]` と `[k, ..rest]` に分ける形に限る。
[ユーザー定義の例](../crates/yu-core/tests/script_queue.rs)では逆に `false` から試す。
任意の関数を要素とするリストへの一般化は未対応。
操作の入力と返答には基本型、基本型を要素とするリスト、`()` を使える。
再開できない操作には返答の型として `never` を使える。

この形の局所再帰では、保存した継続と直ちに呼ぶ継続が同じ計算の行と
戻り値の型を共有する。局所関数の呼び出しで再び handler が設置され、
保護された要求と別の親の要求は呼び出し元へ届く。

```yuami
our first (x:[nondet] _) = x.once
// 'a [nondet, 'r] -> ['r] opt 'a
our front (xs:[nondet] _) = (each xs).once
// 'a [nondet, 'r] -> ['r] opt 'b where 'a: Fold(item = 'b)
our read xs = case (each xs).once: nil -> 0, just x -> x
// 'a -> ('b | int) where 'a: Fold(item = 'b)
first (nondet::reject())
front (if nondet::branch(): [] else: [7,8])
read []
```

結果は順に `opt::nil`、`opt::just 7`、`0` となる。最後の例では
`just` の中身と `nil` の腕の `int` が結果型に入る。
[`opt` とユーザー定義の enum のテスト](../crates/yu-core/tests/script_rows/once.rs)
では、型引数が一つで再帰せず、その引数を直接 payload とする場合を扱う。
継続を保存できる operation の返答はスカラーまたは `()` に限る。

再開後の要求は制御フローから保守的に求める。巻き直しの後に同じ handler が
捕捉する要求が残っていないときは、再開部分に続いて値の腕を実行する。
例えば `h (k 1) + h (k 2)` で再開部分と値の腕がそれぞれ一度ずつ外に
要求を送る場合、単発の外側の handler は四段必要になる。
同じ handler が再び捕捉しうる場合はループと区別できないことがある。
また、裸の再開しか実行しない経路でも値の腕の要求が静的に残る場合がある。

関数内で `if b: ask::one() else: ask::two()` と選ぶだけなら、一方の
継続にもう一方の要求は残らない。`ask::one() + ask::two()` では一方を
捕捉して裸の継続を再開すると、次の要求が外側に届く。
[script_suffix.rs](../crates/yu-core/tests/script_suffix.rs) では同じ操作を
連続して送る例についても、再開ごとにどの要求が残るかを検査する。
非再帰の関数が同じ関数を二度呼んだときは、呼び出しごとにどの要求が
残っているかを区別する。例えば `send` が一回送信し、`twice` が `send` を
二度呼ぶ場合、`twice x + twice x` を単発の浅い handler で処理するには
四段が必要になる。分岐の左右で `twice` を一度ずつ呼ぶ形なら二段で足りる。
再帰成分では要求の前後関係を有限の表にまとめ、繰り返しの正確な回数は残さない。

### case の判定対象、ガード、本体から操作を送る

```yuami
act ask:
    our get: () -> int
my both(a:[ask] _) = catch a:
    ask::get(), k -> both (k 2) + both (k 3)
my wrap(x:'a):int = both (case (send x): 2 if send x == 2 -> send x, _ -> 20)
my send(x:'b):int = ask::get()
say (wrap 42)
```

最初の要求に `3` を返すとパターンが外れ、`20` を得る。
最初が `2` で次が `3` ならガードが偽になり、やはり `20` を得る。
どちらも `2` の経路だけが本体の要求に進み、そこで `2` と `3` を得る。
表示は全経路を合計した `45` になる。各段で `both` を設置し直すので、
ガードや本体で送る要求にも同じ操作の処理を適用できる。

### 再帰呼び出しで型引数を変える

[polymorphic-depth.yu](playground/polymorphic-depth.yu) の `depth` は再帰のたびに
`x` を組 `(x, x)` に変える。整数、文字列の部分適用、組から始め、順に
`3`、`5`、`7` を表示する。型引数の形に関係なく一つの本体を使う。
引数の評価中の出力や操作の要求はそのまま実行する。

現在はトップレベルで全引数と結果に注釈があり、引数が基本型か裸の型変数、
結果が基本型か一つの引数に由来する型変数の関数を扱う。
連続した関数宣言の間では、解決済みの呼び出し辺から強連結成分を求め、
同じ成分の操作の要求を共有する。検査順を決める段階では、途中の通常関数や
部分適用の呼び出し先もたどる。例えば `wrap x = both (forward x)` で
`forward` が `send` を呼ぶとき、`send` の要求を先に調べる。
[script_suffix.rs](../crates/yu-core/tests/script_suffix.rs) では、この三つの関数を
どの順に宣言しても同じ操作を二度再開できることを検査する。
直接の末尾再帰で結果が基本型の場合は
フレームを再利用する。相互再帰は呼び出しの深さを消費する。
行を確定する前に新しい handler の内側から同じ成分を呼ぶ形には未対応。
[script_poly.rs](../crates/yu-core/tests/script_poly.rs) では再帰の底で要求を送り、
同じ継続を二度再開したときに両方の呼び出し元の計算が復元されることも検査する。

### 組とレコードを操作に渡す

[record-choice.yu](playground/record-choice.yu) では、内側の `skip_zero` は
`left` が 0 の場合だけ `right` で再開する。それ以外のときは外側の
`both` に要求が届き、左と右で一度ずつ再開する。出力は `[2]`、`[4, 6]` の順になる。

操作の入力には組や必須フィールドのレコードも使える。組は位置、
レコードは名前で照合する。余分なフィールドの式も送信時に一度評価する。
腕の `..p` は宣言したフィールド全体を束縛する。
現在は各フィールドが基本型、そのリスト、`()` の場合を扱う。
組やレコードを返す操作と型変数を含むフィールドには未対応。
[script_packets.rs](../crates/yu-core/tests/script_packets.rs) は複数の送信箇所、
コールバックの保護、再開時に共有する変数と送信時の値の違いを検査する。

### エラーを値として取り出す

[error-wrap.yu](playground/error-wrap.yu) では、外側の `choice::pick` が同じ
継続を二度再開する。成功側は `42` を返し、失敗側は `fs_err::not_found` を
送出する。`app_err::up` がこれを `app_err::file` に変換して投げ直し、
`app_err::wrap` が `result::err` に包む。画面には `file(not_found "missing")` と
`[42]` が順に出る。`up` を省いても、`wrap` が直接の `from` を同時に捕捉する。

エラー型を注釈した束縛 `my e: fs_err = fs_err::not_found "missing"` は
エラー値を作り、`e.throw` でその操作を起こせる。[prelude](../lib/std/prelude.yu)
は `fail` を `\e -> e.throw` と定義するので、`fail e` や
`fail (fs_err::not_found "missing")` とも書ける。通常の `catch` で
個別の操作を捕捉してもよい。[回復できない異常終了](../spec/08-errors-std.md#L19)
は `wrap` を通り抜ける。[script_errors.rs](../crates/yu-core/tests/script_errors.rs)
はレコードと組の payload、callback の保護、型の不一致、異常終了も検査する。
この経路の `throw` と標準の `show` は名目タグから選ぶ。任意の role 制約からの
辞書生成や、ユーザー定義の Display による上書きは未対応。

### 継続を返して探索を中断する

[step-search.yu](playground/step-search.yu) は、選択に出会うと `:more k` を返す。
呼び出し元の `case` で同じ `k` を二度取り出し、別々の答えで再開すると、左の枝から
`[11, 12]`、右の枝から `[21, 22]` が得られる。再開後の要求を捕捉するには、
呼び出し元で改めて handler を設置する。継続を関数の引数として渡した場合には、
シンボルの中にあっても高階引数の可視性の規則が適用される。

[msplit.yu](playground/msplit.yu) は、最初の解と残りの計算を `:some (x, rest)`
に入れて返す。解がなければ `:none` を返す。例では先頭の `[11]` を表示してから
`msplit(rest())` で次の `[12]` を得る。探索順と残りの計算を二度呼ぶ例は
[script_msplit.rs](../crates/yu-core/tests/script_msplit.rs)、再開時の局所変数と
外側の変数の扱いは [script_escape.rs](../crates/yu-core/tests/script_escape.rs) で検査する。

再帰的な戻り値を `case` で使うには、通常終了と継続を束縛しない節から、
各シンボルの引数の配置が決まる必要がある。残りの計算への再帰呼び出しを
ジャンプに変換できるのは、引数が `()` で、handler の可視範囲が変わらず、
呼び出しが末尾にあると確認できる場合に限る。

### 二つの探索を交互に進める

[interleave.yu](playground/interleave.yu) は 0 から始まる無限列に、99 だけを返す
計算を組み合わせる。最初の三つの解は `[0]`、`[99]`、`[1]` になる。
`msplit` で一つ取り出すと、右の計算と左の残りを新しい左右の引数にする。
一方が尽きたら、もう一方をそのまま呼び出す。次の解を返す前に止まらない計算は
切り替えられない。[公平性の定理](../lean/Fresh/Logic.md) も同じ前提を置く。

自分自身への末尾呼び出しでは、次の引数を全て退避してから引数の位置に書き戻し、
同じ命令列の先頭へ戻る。基本型の引数と、同じ可視範囲と許可を持つ単位引数の
関数を扱う。新たに加わる残りの計算については、呼び先の集合が一つに定まり、
要求が元の計算の行に収まる場合に対応する。実行例の検査は
[script_tail.rs](../crates/yu-core/tests/script_tail.rs) と
[script_fair.rs](../crates/yu-core/tests/script_fair.rs) にある。

### 継続の列で二つの仕事を交代する

[23_cooperative.yu](23_cooperative.yu) は次のコマンドで実行する。

```sh
target/debug/yuami run examples/23_cooperative.yu
```

`task::split ()` を受け取ると、ハンドラーは継続を列の末尾に残し、
同じ継続を `true` で再開する。最初の分岐では A が始まり、B が列に残る。
`pause ()` も同じように継続を列に残し、直後に `task::transfer ()` で交代する。
交代の際は、列の先頭を取り出して `false` で再開する。
このとき `pause` はそのまま呼び出し元に戻る。

各仕事の末尾でも交代するので、B が終わった後に A の続きが動く。
出力は一行ずつ `A1`、`B1`、`A2`、`B2`、`A3` となる。
実行中の仕事が交代するか終了するまで、他の仕事は進まない。

### それぞれの解から新しい探索を始める

[fair-bind.yu](playground/fair-bind.yu) は、外側の探索で得た各自然数 `n` から
`10 * n` に始まる無限列を作る。`fair_bind` は先頭の列と残りの探索を
`interleave` で交互に進める。最初の8回は順に `[0]`、`[10]`、`[1]`、
`[20]`、`[2]`、`[11]`、`[3]`、`[30]` を表示する。いずれの列も終わるのを
待たずに次の列に進めるが、次の解を探す計算自体が停止しない場合は待ち続ける。

再帰呼び出しの後に処理が残る場合は、戻り先と局所変数を継続と一緒に保存する。
呼び出しごとに `--depth` の残りが一つ減り、復帰時に戻る。
[script_bind.rs](../crates/yu-core/tests/script_bind.rs) では、探索の入れ子、
空の列、同じ継続の再利用、共有変数、要求の可視性も調べる。

### 型引数を持つ操作を二度再開する

[interval-choice.yu](playground/interval-choice.yu) は `act choice 'a` の
`pick: 'a -> 'a` を使う。内側が受け取る値は `2`。同じ継続に `2` と `3` を渡すと、
それぞれ次の `pick` が外側に届き、10倍した値で再開して `[20, 30]` を得る。

[§5.1a](../spec/05-effects.md#L39) に従い、同じ親と操作のうち、その位置から
捕捉できる要求だけをまとめる。各腕は届き得るすべての入力を扱い、再開値は
どの要求にも渡せる必要がある。親の型引数を操作の入力や返答に直接書ける。
現在は基本型とその union、基本型のリストを扱い、許可には `[choice _]` や
`[_]` を使う。型引数を含む複合型の署名には未対応。

[local-echo.yu](playground/local-echo.yu) の `echo: 'a -> 'a` は親に
`'a` を宣言しない。呼び出しごとに別の型が選べる。ここでは一回目が
`int`、二回目が `str` となる。腕は型を知らないまま `branch (k x)` で
同じ値を返し、handler を設置し直す。どちらの要求でも二度再開するので
`ok` が四回出力され、最後に `[42, 42, 42, 42]` が表示される。

呼び出しを一つも書かずに次の定義を `check --types` に渡せる。

```yuami
act relay:
    our echo: 'a -> 'a
our send x = relay::echo x
our h(a:[relay] _) = catch a: relay::echo x,k -> h(k x)
```

```text
send: 'a -> [relay] 'a
h: 'a [relay, 'r] -> ['r] 'a
```

`h` の `'a` は計算全体が返す値の型である。各要求で `x` が持つ型は腕の中だけで
使える。別の腕の値や `1` で再開する定義は、未使用でも型エラーになる。
`h(k x)` を `k x` に変えると、再開後の要求は外に届き得るため、
型は `'a ['r[relay]] -> ['r] 'a` になる。

操作固有の型変数は入力や返答に直接現れる形を扱う。抽象値を閉じ込めた
クロージャの持ち出しは拒否する。操作ごとの role 制約には未対応。

### 状態を書き換えた場合と元のままの場合を一緒に調べる

次の例では、`put` の腕で同じ継続を二度再開する。最初は書き込んだ値を、
次は以前の値を持つ handler を設置する。後続の `get` がそれぞれの状態を読む。

```yuami
act state 'a:
    our put: 'a -> ()
    our get: () -> 'a
our h n (a:[state _] _) = catch a:
    state::put v,k -> h v (k()) + h n (k())
    state::get(),k -> h n (k n)
our put x = state::put x
our get () = state::get()
our work x = {put x; [get()]}
our run n x = h n (work x)
run 2 7
```

`run 2 7` の結果は `[7, 2]` である。最後の行を取り除いても、次の公開型が得られる。

```text
put: 'a -> [state 'a] ()
get: () -> [state 'a] 'a
work: 'a -> [state('a | 'b)] list 'b
run: 'a -> 'b -> list ('a | 'b)
```

`work` の行では、書き込みと読み出しを一つの `state` の欄に表示する。
この段階では、読み出す値と書き込んだ値が同じだとは決まらない。
`run` では `h v` と `h n` の両方が `get` に応答するため、両方の入力型が結果に現れる。
`h n (k())` だけにすると、書き込みは読み出しに影響しない。

[行の検査例](../crates/yu-core/tests/script_rows/families.rs) は
再帰、callback の保護、同じ親の一部の操作だけを捕捉する場合も扱う。
浅い再開では、同じ callback を二度呼ぶと、最初の操作を捕捉した後も
次の操作が外に届き得る。公開型の行に同じ項目が一つしかなくても、
実行回数を一回に限定することはできない。

### 分岐と繰り返しで応答の型が変わる例

```yuami
act channel 'a:
    our ask: () -> 'a
my inner n (a:[channel _] _) = catch a: channel::ask(),k -> k n
my outer x (a:[channel _] _) = catch a: channel::ask(),k -> outer x (k x)
our work b=if b: channel::ask()
else: channel::ask()
our run n x b=outer x (inner n (work b))
```

どちらの枝でも要求は一回なので、応答は常に `n` である。
`work` の型は `bool -> [channel 'a] 'a`、`run` の型は
`'a -> any -> bool -> 'a` になる。二つの応答変数は、行と結果で常に
一緒に現れるので一つの名前で表示する。組 `(channel::ask(), channel::ask())`
にすると、各要素が別の応答を指すため `('a, 'b)` と表示する。

`else` の本体を次の二行にすると、二度目の要求は外側に届く。

```yuami
else:
    channel::ask()
    channel::ask()
```

`run` の型は `'a -> 'b -> bool -> ('a | 'b)` となる。
`run 1 7 true` は `1`、`run 1 7 false` は `7` を返す。
この区別は応答の型に使う。再開後に起こり得る操作の行は上界のまま残す。
[繰り返しのテスト](../crates/yu-core/tests/script_rows/multiplicity.rs) では、
`for` の本体に要求が一つしかなくても、二周目以降の応答を受け取れない
型注釈があれば、関数を呼ぶ前に拒否する。

### ユーザー定義の handler が再開する範囲

```yuami
act channel 'a:
    our ask: () -> 'a
act choice:
    our pick: () -> bool
my handle (a:[choice] _) = catch a: choice::pick(),k -> handle (k true) + handle (k false)
our work ()=handle({my b=choice::pick();my n=channel::ask(); n})
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
our run ()=outer(inner(work()))
run ()
```

`handle` は `pick` の直後から二度、同じ handler で包み直して計算を続ける。
どちらの再開にも `ask` が含まれる。最初は `inner` が `1` で再開する。
この再開は裸なので、次の `ask` は `outer` が受け取る。結果は `1+7` で `8` になる。
Yulang2 軽量版ではどちらも外側に届いて `14` になる違いを
[比較スクリプト](../web/playground/scripts/originals.mjs)で検査する。

`work` の本体で二つの束縛を入れ替えると、`ask` は `pick` より前に一度だけ起きる。
この場合は `1` を二度使うので結果は `2` になる。たとえば外側の応答を文字列に
変え、受け手を `my n:int=channel::ask()` にした場合、上の順では `run` の定義が
型エラーになり、入れ替えた順では受理される。

計算引数から直接転送される行と、継続から戻る行には、同じ要求が現れることが
ある。回数を数えるとき、同じ継続を一度使うだけの経路は一回分とする。
二度使う腕があるときは、その腕の操作が捕捉できる位置から先を調べる。
この区別は [直接の catch、別の関数を通した呼び出し、保護された要求](../crates/yu-core/tests/script_rows/shots.rs)
でも検査する。

### handler の腕自身が別の要求を出すとき

`ask` を `pick` の腕に移すと、継続を二度呼んでも、その腕に入ったときの
`ask` は一回で済む。上の `channel`、`choice`、`inner`、`outer` を使って
次のように書ける。

```yuami
my handle (a:[choice] _) = catch a:
    choice::pick(),k -> {my y:int=channel::ask();y + handle(k true) + handle(k false)}
our one ()=handle({my x=choice::pick();1})
our two ()=handle({my x=choice::pick();my z=choice::pick();1})
outer(inner(one()))
outer(inner(two()))
```

`one` は腕に一度だけ入り、結果は `1 + 1 + 1 = 3` となる。`two` は最初の腕の
二つの再開先で、それぞれ次の `pick` を捕捉する。腕には合計三回入り、
`ask` の応答が順に `1, 7, 7`、最後の `1` が四つで、結果は `19` となる。
外側の応答を文字列に変えると、`one` はそのまま使えるが、`two` では
二回目以降の応答が `y:int` に合わない。別の関数で二度 `pick` を呼んでから
その計算を渡す場合にも、一般化の際にこの区別を保つ。

行には、腕に入るか分からなくても腕の要求を残す。失敗し得る guard がある場合や、
腕の計算から再開する部分を分離できない場合には、実際には一度しか起きない
要求にも外側の応答の型が必要になることがある。

### guard で再開してから次の腕を探すとき

一つの要求に対して、実行する腕の本体は高々一つだが、そこに至るまでに
複数の guard を評価することがある。どの腕も選ばれなければ、要求を外へ転送する。

```yuami
act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k 7)
act choice:
    our pick: () -> bool
our handle(a:[choice] _)=catch a:
    choice::pick(),k if k false -> true
our work ()=handle({my b=choice::pick();my n:int=channel::ask();say n;b})
our run ()=outer(inner(work()))
my more(x:[choice] _)=catch x: choice::pick(),k -> more(k true)
more(run())
```

`k false` は `pick` の先を実行する。`inner` が `ask` に `1` と答え、
`say n` が `1` を表示して `false` が guard に戻る。腕を選べなかったので、
`more` が同じ `pick` を受け取り、今度は `true` で再開する。二度目の
`ask` に答えるのは `outer` で、`7` を表示して `true` を返す。

`outer` の応答を `"s"` に変えると、二度目の応答が `n:int` に合わない。
`more` と最後の呼び出しを省いても `run` の定義で型エラーになる。
一方、`ask` と `say n` を `pick` の前に移すと、どちらも一度しか実行しない。
この順なら `outer` の応答が文字列でも `1` を一度表示して `true` を返す。
[次の腕が再開する場合や、保護された要求を渡す場合](../crates/yu-core/tests/script_rows/shots/guards.rs)
も検査する。

### 条件の途中から計算をやり直すとき

```yuami
act channel 'a:
    our ask: () -> 'a
my inner(a:[channel _] _) = catch a: channel::ask(),k -> k 1
my outer(a:[channel _] _) = catch a: channel::ask(),k -> outer(k "s")
our work ()=if channel::ask() == any [2,3]: 1 else: 0
our run ()=outer(inner(work()))
run ()
```

最初に `inner` が `1` を返す。その後で `any` が比較を二度試す。
どちらの比較でも左辺はすでに `1` なので、結果は `0` になる。
比較の左右を入れ替えると、最初の比較が失敗した後に `channel::ask()` も
やり直す。二度目に応答するのは `outer` で、`"s"` を数値と比較できない。
この場合は末尾の `run ()` を消しても、`run` の定義で型エラーになる。

標準の `if`、`not`、`and` と `or` の各辺、明示した `junction::junction`
が再開の範囲を区切る。保護中の要求はその場所での再開を起こさない。
順序の分からない部分に選択と別の要求が両方ある場合、推論器はその部分で
要求が繰り返される可能性を残す。

### fold の初期値と二つの応答

```yuami
act channel 'a:
    our ask: () -> 'a
my inner n (a:[channel _] _) = catch a: channel::ask(),k -> k n
my outer x (a:[channel _] _) = catch a: channel::ask(),k -> outer x (k x)
our work {xs,z}=xs.fold z (\s x -> channel::ask())
our run n x z xs=outer x (inner n (work {xs,z}))
run true "s" 0 []
run true "s" 0 [1]
run true "s" 0 [1,2]
```

`fold` は初期値を一度だけ評価し、要素ごとに累積値を応答で置き換える。
空なら初期値の `0`、一つなら `inner` の `true`、二つ以上なら `outer` の
`"s"` が最後に残る。`run` の結果型には引数 `n`、`x`、`z` の型の union が現れる。
要求を一段目に移して `\s -> {my v=channel::ask(); \x -> v}` と書いても同じである。
[条件と fold のテスト](../crates/yu-core/tests/script_rows/replay.rs)も参照。

### 操作にリストを渡し、継続にリストを返す

[list-ports.yu](playground/list-ports.yu) は `list int -> list int` の操作を
2回呼ぶ。最初の要求は内側が受け、受け取った `[7]` に `1` と `2` をそれぞれ
足して継続を二度再開する。裸の継続は内側の handler を設置し直さないので、
次の要求はどちらも外側に届く。外側が両方の末尾に `9` を足し、最終的な
出力は `[7, 1, 9, 7, 2, 9]` となる。

同じ定義を `our` で公開すると、呼び出しのない段階で次の型が付く。

```text
branch: list int ['r[batch]] -> ['r] list int
outer: list int [batch, 'r] -> ['r] list int
work: int -> [batch] list int
```

`branch` は再開後の要求を外に渡すため、結果の行に `batch` が残り得る。
`outer` は再開先を再び包むので、見えている `change` を取り除ける。
同じ腕に両方の再開があるときは、外に渡す経路の要求を残す。
[両版の比較](../web/playground/scripts/originals.mjs) では、Yulang2 軽量版が
この例で二度とも外側へ渡し、`[7, 9, 9]` を出力する違いも検査する。
0.2.0-preview の捕捉と再開は [§5.2–5.4](../spec/05-effects.md) に従う。

[§6.5](../spec/06-roles.md#L398) に従い、型が決まった `xs: list int` は
`list float` を要求する継続にそのまま渡せない。`[..xs]` で新しく構築すると、
構築時に各要素を変換できる。[script_list_ports.rs](../crates/yu-core/tests/script_list_ports.rs)
で操作の転送、保存した継続、各腕とコールバックの型を検査する。
[定義時の検査](../crates/yu-core/tests/script_rows/list_ports.rs) は
操作の引数と返答を別々に扱い、使用箇所がなくても不正な再開を拒否する。
`our copy xs = [..xs]` では `'a -> list 'b where 'a: Fold(item = 'b)` を推論する。

### 再帰の途中で止めた計算を二度再開する

[recursive-lists.yu](playground/recursive-lists.yu) の `collect 3` は最後の要素を
`ask::get()` で要求する。`suspend` が返す継続には、呼び出し元に戻って
`1`、`2`、`3` を順に先頭に足す処理が残っている。`finish 42` と `finish 88`
はそれぞれ同じ地点から再開し、次の2行を表示する。

```text
[3, 2, 1, 42]
[3, 2, 1, 88]
```

[script_layout.rs](../crates/yu-core/tests/script_layout.rs) は、再帰の戻り値に対する
`+` が数値の加算かリストの連結か後から分かる例と、末尾呼び出しで二つの
リストの位置を入れ替える例も含む。

### 探索結果のリスト

[all-paths.yu](playground/all-paths.yu) は [§5.2](../spec/05-effects.md) の
`all_paths` を使い、`[11, 12, 21, 22]` と `66` を表示する。値の arm で
解を一つのリストに入れ、操作の arm で左右の継続が返すリストを順に結合する。
探索を打ち切る操作で `[]` を返す例は [script_lists.rs](../crates/yu-core/tests/script_lists.rs) にある。

`collect: 'a [nd, 'r] -> ['r] list 'a` なら、
`our first (x:[nd] _)=(collect x)[0]` から `'a [nd, 'r] -> ['r] 'a` を推論する。
空のリストでは実行が異常終了する。受け手と添字の評価で発生する effect は
ともに残る。
[推論と評価順のテスト](../crates/yu-core/tests/script_rows/lists.rs) を参照。

`use std::list::*` で `Index` を開くと、受け手が未確定のときに
[§6.3](../spec/06-roles.md) の関連型を使える。

```yu
use std::list::*
our at xs i=xs[i]
our go x=at [x] 0
(go true, go "hello")
```

`at` の型は `'a -> 'b -> 'c where 'a: Index('b, value = 'c)` となる。
`go` では list の実装を選び、添字が整数で結果が要素型と分かるため、
型は `'a -> 'a` となる。受け手に `index` field があると既に分かっていれば、
`r[i]` は `r.index i` と同じくその field を呼ぶ。
[添字のテスト](../crates/yu-core/tests/script_rows/index.rs) では、field に入れた
関数に応じて添字の計算を捕捉する場合と転送する場合も扱う。
ユーザー定義の全ての `impl` について公開型を推論できるわけではない。

先頭が決まっても後ろの枝まで評価する。左の枝が `42` を返し、右の枝が
`later::observe()` を要求する場合、外側の handler が継続を二度再開して
結果を足すと `84` になる。Yulang2 の軽量版では `(collect x)[0]` と直書きすると
この `later` が型から消え、この例の実行時に Wasm が停止する。
`{my ys=collect x; ys[0]}` と置けば旧版でも行と値が一致する。
0.2.0-preview は [§3.2](../spec/03-expressions.md) に従い、どちらでも受け手の行を残す。
[両版の比較](../web/playground/scripts/originals.mjs) では旧版の値を後者で調べる。

通常のスクリプト用 VM は基本型を要素とするリストの結合、添字、`for`、リストと
有限な整数範囲の spread を扱う。`[0, ..(1..3), 4]` は `[0, 1, 2, 3, 4]` になる。
リストを結合するときは左右の不変なデータを共有する。添字アクセスでは各枝の長さを
使って必要な側だけをたどる。現在の木には高さの制限がなく、偏った結合を繰り返すと
読み出しの費用が線形になる場合がある。`for` は未訪問の枝を記憶し、反復を途中で
打ち切っても残りを展開しない。継続の再開で位置が戻ると、その位置から走査し直す。
表示などで必要になった配列は別名からも再利用する。添字を指定した参照の更新では
配列をコピーする。入れ子のリストの動的な結合、任意の `Fold` を使う spread は未対応。

## 基本型の別名

[§4.6](../spec/04-types.md#L214) の `type meters = int` は `int` の別名を作る。
次の例は `43` を返す。

```yuami
type meters = int
my d: meters = 42
d + 1
```

[script_aliases.rs](../crates/yu-core/tests/script_aliases.rs) は同一ファイル内で
基本型にたどり着く別名の連鎖、数値変換、リストの要素注釈、関数と
`impl` の型指定を検査する。型引数を取る別名、未解決の循環、別名を公開する
モジュールは未対応。`type … with` は別名の解決の対象外となる。

## 計算で得た関数の型

[§4.7](../spec/04-types.md#L259) に従い、`my id = \x -> x` のようなラムダは
使う場所ごとに型を決められる。次の `id2` は計算の結果なので、呼び出し間で
引数と結果の型を共有する。

```yuami
my id2 = (\f -> f) (\x -> x)
id2 true
id2 1
```

このままなら `bool | int` で両立し、`run --print-roots` は `[true, 1]` を返す。
後ろの二行を `if id2 true: (id2 1) + 1 else: 0` にすると、
共通の結果型が条件と加算の両方を満たせないため型エラーとなる。

[script_weak.rs](../crates/yu-core/tests/script_weak.rs) は名前に束縛した関数の
別名、部分適用、タプルとレコードの同じ位置に現れるスカラーを検査する。

計算で得た関数をトップレベルで保存すると、異なる再帰の組から参照しても、
同じ値とその別名は一組の弱い型変数と行を共有する。例えば次の `saved` は
呼び出しが一つもないときに `'_a [ask, 'r] -> ['r] '_a` となる。

```yuami
act ask:
    our get: () -> int
my h(n:int,x:[ask] _) = catch x: ask::get(), k -> h(n,k n)
our saved = h 1
```

`our a () = saved (ask::get())` を加えると、`a` は `() -> int` となる。
さらに `my alias = saved` と `our b () = alias true` を加えると、
`a` と `b` はともに `() -> int | bool` となる。別に `h 1` を評価して
保存すれば、先の `saved` と独立した型変数を持つ。

[検査例](../crates/yu-core/tests/script_rows/stored.rs)では、再開を同じ handler で
包む場合と浅い再開だけの場合、保護された要求、別の親の要求、スカラーを
要素とするリスト、`Add` と `Fold` の制約を扱う。
[構造を含む例](../crates/yu-core/tests/script_rows/structured.rs)では、
`my p = id id` の後で初めて型変数が関数、レコード、タプル、入れ子のリスト、
`opt` に決まる場合も扱う。関数とリストのように異なる構造が同じ弱い型変数に
入る場合や、分割代入で取り出した関数の共有には、公開型を表示できない形がある。

[異なる handler を選ぶ例](../crates/yu-core/tests/script_rows/joined_handlers.rs)では、
`ha` が `a`、`hb` が `b` を処理する。`our h c = if c: ha else: hb` の公開型は
`bool -> 'a [_[a, 'e][b, 'e]] -> ['e] 'a` になる。
両方の残余は[共起する位置で同じ名前を使う](../spec/07-display.md)。
`h c (if d: a::get() else: b::get())` に残る行は `[a, b]` である。
実行時は選んだ handler の内側で計算引数を評価する。

普通の関数と handler を選ぶ場合は、普通の関数を通る経路で入力の行全体が残る。

```yuami
act a:
    our get: () -> int
act sel:
    our pick: () -> bool
my ha(x:[a] _) = catch x: a::get(), k -> ha(k 4)
my id x = x
our h {on=true} = if on: ha else: id
our g () = h(a::get(), on=sel::pick())
my outside(x:[a] _) = catch x: a::get(), k -> k 10
my both(x:[sel] _) = catch x: sel::pick(), k -> k true * 100 + k false
both (outside (g ()))
```

`h` の型は `{on?: bool} -> 'a ['e[a, 'e]] -> ['e] 'a`、`g` の型は
`() -> [a, sel] int` となる。`sel::pick()` の継続を `true` で再開すると
`ha` が要求を捕捉して `4` を返す。`false` で再開すると `id` に渡す引数を
評価する際に `outside` が捕捉して `10` を返す。式全体の値は `410` となる。

両版で読める `our g () = h({on:true,}, a::get())` に置き換えた場合、
`g` は両版とも `() -> [a] int` になる。[比較テスト](../web/playground/scripts/originals.mjs)
では、Yulang2 は `h` を `{on?: bool} -> 'a -> 'a` と表示し、`outside (g ())` は
`10` を返す。0.2.0-preview は選んだ関数の許可で引数を評価するため、この例では
`ha` が捕捉して `4` を返す。`on:false` なら両版とも `10` になる。

## モジュールとテスト

`mod helper;` で入力ファイルと同じ場所の `helper.yu` または `helper/mod.yu` を
読み込む。両方がある場合はエラーとなる。標準入力からの実行では
ファイル形式の子モジュールを読み込まない。
同じ band 内の値と関数について、インラインの子モジュール、修飾した名前、
単独の `use`、別名、一括の `use` を扱う。子からは親の `my` が見える。
親から子を通して見える値は `our` と `pub` に限られる。

```yuami
mod util:
    pub apply f x = f x
use util::apply as invoke
our relay f x = invoke f x
```

`yuami check --types` は `util::apply` と `relay` の両方に
`('a -> ['e] 'b) -> 'a -> ['e] 'b` を表示する。
`invoke` は同じ宣言の別名なので、呼び出すたびに `util::apply` の行を具体化する。
複数のモジュールにまたがる相互再帰も、依存関係に従ってまとめて推論する。
親の `act` の操作は子の関数や handler からも使える。
子から呼び出した effect method の腕では、`act` の宣言位置で見えていた名前を使う。
ルートに宣言した `role` と `struct` の組み合わせは、インラインの子モジュールでも、
別ファイルに置いた子モジュールでも使える。下記の `Pick` がその例である。
[行と公開型のテスト](../crates/yu-core/tests/script_rows/modules.rs) に使用例がある。

`yuami run FILE` と `yuami check FILE` ではテストモジュールを飛ばす。
`yuami test FILE` は名前付きと無名のテストモジュールの束縛を一件ずつ実行する。
各回に必要な初期化だけを宣言順に一度ずつ実行し、標準出力を個別に記録する。
[テスト用のライブラリ](../lib/std/testing.yu) の `assert` が失敗すると、
そのテストの名前と出力を標準エラーに表示して次のテストに進む。
成功数と失敗数は標準出力に表示する。外部ファイルへの変更は残る。
[CLI のテスト](../crates/yu-core/tests/cli_test_runner.rs) に実行例がある。

子モジュールの `struct` は公開された構成子を修飾名や別名で呼び出せる。
次の `secret` は `with:` の内側でのみメソッドとして見える。

```yuami
pub mod owner:
    pub struct point { x: int } with:
        my p.secret = p.x
        our p.expose = p.secret
(owner::point { x: 42 }).expose
```

結果は `42` になる。最後の `.expose` を `.secret` に変えると、
外側では `secret` フィールドが必要になり、`owner::point` にはないため型エラーになる。
[script_modules.rs](../crates/yu-core/tests/script_modules.rs) では同名のフィールドがある場合も検査する。
別 band、再公開、グループでのインポート、子モジュール内の `act` 宣言は未対応。

## 文字列の照合

`case` の文字列リテラルは全文の一致を調べる。たとえば `":tag"` はコロンを
含む文字列そのものに一致する。`~"GET :resource"` は `GET users` から
`users` を取り出す。入力が余る `GET users now` は次の腕に進む。
`case` と `catch` で同じ字下げに `~"…"` の腕が続く場合は、改行で区切れる。
関数に短縮形の parser を渡すときは
`matches (~"GET :resource") "GET users"` のように括弧で囲める。

[script_rule.rs](../crates/yu-core/tests/script_rule.rs) は `rule { ... }` の
連接、左からの選択、貪欲な反復、`word` と末尾の `..`、文字列の捕捉と
ガードを検査する。[名前付き parser と入れ子の例](../tests/yulang/regressions/runtime/parser_pattern_case.yu)
では `use std::text::parse::*` で読み込んだ `word` を使う。
文字列用の `[parse char str_error (int, int) (str, int, int)]` は `[parse]` とも書ける。
`parse::item()` で読んだ 1 文字を文字列にするときは `.to_string` を使う。
`rule { pair = (left = word ":" right = word) }` の腕では
`pair.left` と `pair.right` を参照できる。

`read_prefix` は残りの入力も返す。同じ parser を `case` の腕で使う場合は、
残りが空のときだけガードに進む。名前付き関数の戻り値を捕捉でき、
`parse` 以外の効果は外へ伝わる。関数呼び出しを含む列の反復と
`rule` 内の選択、反復結果をリストや `opt` に束縛する形は未対応。

## 文字列と設定ファイル

[設定ファイルの例](playground/config.yu)は、文字列を
[`std::text::config::parse`](../lib/std/text/config.yu) に渡す。
`c.get "" "port"` は最初の節の前にある `port` の値を `opt str` で返す。
同じ節の同じキーには最後の値を使う。空白を除いた後で `#` から始まる行と、
節名にも代入にもならない行は読み飛ばす。最初の `=` より後ろにある `=` は値に残す。
`c.sections` は無名の節を先頭に、各節を最初に出現した順で返す。
同じ節を再び開くと、既存の項目に続けて追記する。空の節とキーの重複も残る。
`std::text::config::load` はパスを文字列で受け取り、ファイルを読んでから解析する。

```sh
target/debug/yuami run --print-roots -e 'my c = std::text::config::parse "[db]\nport=8\nport=9"
c.sections.map (\s -> (s.name, s.entries))'
```

結果は `[("", []), ("db", [("port", "8"), ("port", "9")])]` となる。
[`list.map`](../lib/std/data/list.yu) の型は
`list 'a -> ('a -> ['e] 'b) -> ['e] list 'b` で、各要素に先頭から一度ずつ関数を適用する。
可変長のリストを要素内に持つ列は、一段の入れ子の読み出しと走査に対応する。

[`std::text::str`](../lib/std/text/str.yu) の `s.to_int` は先頭の符号と十進数字を読み、
整数に変換できないときは `nil` を返す。空白を許す場合は先に `s.trim` を使う。
`s.len` と `index_range_raw` は Unicode スカラー値を単位とする。
[script_text.rs](../crates/yu-core/tests/script_text.rs) では、空の区切り文字や
符号だけの入力、構造体の非公開フィールド、型注釈を付けた組のリストも検査する。

## モックサーバーの再開

```sh
target/debug/yuami run --host mock-server --print-roots -e '{
    my req = net::serve 8080
    req.respond req.payload
    req.payload.to_utf8_lossy
}'
```

`mock-server` はソケットを開かず、`first` と `second` の二つの要求で
同じ `accept` の継続を順に再開する。各応答が一度ずつ出力され、
最後に `run roots ["first", "second"]` と表示される。
[標準ライブラリ](../lib/std/io/net.yu)の `server::respond` を同じスロットに
もう一度使うと、`net_err::closed` を含む失敗値が返る。
[回帰テスト](../crates/yu-core/tests/script_net.rs)では利用者の handler が先に
要求を捕捉する場合も検査する。

## 移植元と照合

移植元は `yulang2-oracle`（`a58eefc31`）の `examples/` と
`web/playground/src/main.ts` の 19 例。公開例で REPL の表示に依存した箇所は
`say` を付けた。変換宣言の例は往復後の値 `7` を表示する。
[ブラウザーでの実行手順と移植状況](../web/playground/README.md)には、
明示的な handler への変更と探索順の違いも記載している。
playground のうち既にパーサーの検証対象になっていたソースは
[`web/playground/examples/`](../web/playground/examples/) から直接読み込む。
出力とエラーの照合は [scripts.rs](../crates/yu-core/tests/scripts.rs)、
[junction.rs](../crates/yu-core/tests/junction.rs)、
[attached_impl.rs](../crates/yu-core/tests/attached_impl.rs) にある。
[script_blocks.rs](../crates/yu-core/tests/script_blocks.rs) は別途、再帰とクロージャを
使う playground の構文テスト用ソースも実行する。
[script_apply.rs](../crates/yu-core/tests/script_apply.rs) は高階関数の例で
`twice (\x -> x + 1) 20` が `22` を返すことを確かめる。旧版の `dump-poly` が
表示した公開署名や残余の effect 行の照合は含まない。

## コンパイラの範囲

[スクリプトの入口](../crates/yu-core/src/effect/nominal/syntax/script.rs) から
[通常の推論器](../crates/yu-core/src/effect/nominal/syntax/branch.rs) に、
単引数の関数と値の宣言、途中の式をまとめて渡せる。先頭に置いた `enum` と
その一括インポート、`role` と `impl`、`act` のうち通常の推論器が扱う形も対象になる。
関数とリテラルは前方参照できる。計算を伴う値は、関数を経由して読む場合も
初期化順を検査する。未使用の関数も検査し、各式の評価が成功した順に結果を取り出す。
[script_order.rs](../crates/yu-core/tests/script_order.rs) が両方の CLI コマンドを検査する。
単引数の算術式については、入力の種類が既知なら、整数以外の型で使う呼び出しに
専用の本体を生成できる。一般の演算子制約を伴う多相再帰には対応していない。

同じモジュール内で同名の `pub` または `our` の値を二度宣言するとエラーになる。
間に `my` があっても、先の公開名は重複検査の対象に残る。
[script_patterns.rs](../crates/yu-core/tests/script_patterns.rs) は、トップレベル、
ブロック、関数の引数でのタプルとレコードの分割代入を検査する。レコードでは
別名、先に束縛した名前を使う既定値、全体の束縛にも対応する。

ブロックや高階関数を含むスクリプトは、閉じたプログラムを特殊化する。
形の決まったタプル、リスト、レコードの各要素を
既存の単相化コンパイラに渡す。局所的な可変束縛は VM のスロットに置き、読み出しごとに
値を保存する。後の書き込みは保存済みの値に影響しない。
`my &b = &a` で同じ参照を束縛し、関数の引数・戻り値として受け渡せる。
条件分岐が返す参照は、その時点で選ばれた更新先を保持する。
局所の参照を作ったブロックの外での読み書きには対応していない。

[script_surface.rs](../crates/yu-core/tests/script_surface.rs) では、これらの参照に加え、
整数の半開区間 `0..<10`、最後の引数に計算を渡す `|`、ブロック内の
`my x = f do` を検査する。この形の `do` は、後続の文を本体とする
コールバックを引数の位置に置く。パイプの右辺では通常の関数適用と
`sub` を扱う。任意の `catch` への適用は未対応。

[§3.3](../spec/03-expressions.md#L104) の関数と構造体の method は、
引数を一つずつ適用できる。次の例は `2`、`5`、`10` を順に表示する。

```yuami
my f {x = 0} y = x + y
say: f(2)
say: f(2, x = 3)
my g = f(x = 9)
say: g 1
```

`f(...)` では、名前つき引数を先頭の record にまとめて各引数の渡し先を決める。
値として渡す式は記述順に評価し、計算引数は使用箇所まで評価を保留する。
すべての field に既定値があり、先頭の位置引数が record 以外だと分かる場合は
空の record を補う。`f()` は unit を一つ渡す。明示した record で部分適用すると、
省略した field の既定値はその時点で評価され、後の呼び出しで再評価されない。

`if` は両腕を検査し、実行時に選んだ腕の値だけを読む。
たとえば `if true: false else: 1` は `bool | int` として使える。
`int` が必要な位置に置くと、どちらの腕が実行されるかによらず型エラーになる。
`else` のない条件式は [§3.6](../spec/03-expressions.md#L214) の `opt` を返す。
`if b: 7` と `7 if b` は、真なら `opt::just 7`、偽なら `opt::nil` になる。
`elsif` でつないだ場合は最初に成立した腕だけを一度包む。
`x if a if b` は `(x if a) if b` と読むため、`b` から評価して二重の `opt` を返す。

整数の範囲やスカラーのリストを渡した `for` は反復対象を一度だけ評価し、本体を繰り返し実行する。
`0..` のような開いた範囲は終了条件を持たない。
`last` と `sub` の `return` は対応するスコープの末尾へ移る。
`Script::run` の深さはスカラー関数の呼び出しに適用する。
コマンドでは `run --depth 200000` のように指定でき、既定値は 65,536。
末尾呼び出しではスタック上の領域を再利用し、論理上の深さは通常の呼び出しと
同じだけ消費する。
反復回数には上限を設けていないので、停止しない入力もある。

[§5.9](../spec/05-effects.md#L356) の `junction`、`any`、`all` は
[標準ライブラリ](../lib/std/control/junction.yu) で定義する。
`07_junction.yu` は次の条件を評価し、`1` を表示する。

```yuami
if all [1, 2, 3] < any [2, 3, 4]: 1 else: 0
```

左の各要素について、それより大きい要素を右から探す。比較は選択の要求を
外へ渡す。`if` の条件、`case` と `catch` の各 guard、`not` の引数、
`and` と `or` の各辺が個別に要求を処理する。
右辺の評価は短絡しなかったときに限る。手動で囲むには `junction::junction` を使う。
明示した呼び出しと `.junction` は標準ライブラリの `catch` を実行する。
浅い継続を再開するたびに同じ handler で包み直す。自動捕捉には VM の選択用の
命令を使う。標準 `junction` を捕捉するユーザー定義の腕があれば、そのプログラムでは
自動捕捉にもライブラリの handler を使う。腕のパターンやガードが外れた後の
転送と、裸の継続を再開した先の要求も外側の条件に届く。

```yuami
our f x = case x:
    b if b == any [2, 3] -> 1
    _ -> 2
f 3
```

この例では `b == 2` が偽でも、`b == 3` を試してから最初の腕を選び、`1` を返す。
`catch` の通常終了と operation の腕にも同じ規則を使う。パターンが外れた腕の
guard は評価しない。照合対象や選ばれた本体の `junction`、呼び出し元が保護した
要求は guard では捕捉しない。
[回帰テスト](../crates/yu-core/tests/script_rows/arm_conditions.rs) では、
guard の中で `k (any [false,true])` が二度再開しても本体を一度だけ実行することを検査する。

```yuami
our choose xs = if any xs == 2: 7 else: 8
// 'a -> int where 'a: Fold(item = ('b & float))
our test (x:[junction] bool) = 7 if x
// bool [junction, 'r] -> ['r] opt int
our inner f = if f(): false else: true
our pick () = junction::or()
our via () = inner pick
// () -> [junction] bool
if via(): 7 else: 8
```

`choose` の結果は整数でも、要素の型には比較のための上界が残る。
`test` は捕捉可能な三操作だけを除き、保護済みの出現を `'r` に残す。
`inner` にはコールバックを捕捉する許可がないため、`pick` の要求が外側に届く。
最後の式は真の選択で失敗し、偽を試して `7` を返す。
`inner (f: () -> [junction] bool)` と許可を付けた場合は、内側で真が選ばれて
`inner` が偽を返し、最後の式は `8` になる。[型と実行のテスト](../crates/yu-core/tests/script_rows/conditions.rs)
でこの違いを検査する。

受け手だけで選ぶ role では、各メソッドに具体的な primitive の戻り型を指定できる。

```yuami
role Measure 'a:
    our a.score: int
    our a.active: bool
impl int: Measure:
    our x.score = x + 2
    our x.active = x == 2
our measure x = (x.score, x.active)
measure 2
```

`measure` は `'a -> (int, bool) where 'a: Measure` になり、最後の式は `(4, true)` を返す。
`impl` がないときは受け手の型、同じ受け手に候補が複数あるときは各宣言の位置を
`yuami run` が表示する。具体的な戻り型のメソッドと関連型を返すメソッドを
一つの role に混在させる場合は未対応。

[§6.2](../spec/06-roles.md#L45) の `with:` に置く `impl` では、外側の構造体が
role の第1引数になる。`11_attached_impl.yu` の `p.pick 0` と `p.pick true` は、
それぞれ `pair` の左と右の値を返す。出力は `(10, false)` になる。
同じ入力に複数の候補がある場合、結果に型注釈を付けても曖昧さは解消しない。

[11_attached_impl.yu](11_attached_impl.yu) の `role Pick` と `struct pair` の
宣言に次のコードを続けると、`methods::at` は二つの入力と関連型の関係を
公開型に残す。`left` と `right` は同じ関数を別々のキーで使う。

```yuami
mod methods:
    pub at x k = x.pick k
use methods::at
our left x = at (pair {left:x, right:false}) 0
our right x = at (pair {left:x, right:false}) true
(left 42, right 5)
```

```text
methods::at: 'a -> 'b -> 'c where 'a: Pick('b, value = 'c)
left: 'a -> 'a
right: any -> bool
```

最後の式は `(42, false)` を返す。受け手の型から同名のフィールドが分かる場合は
そのフィールドを優先する。`at` の定義で `Pick` を選択した場合、呼び出し時に
同名のフィールドが見つかっても `Pick` の実装を使う。キーの式は本体で使わなくても
一度評価する。[型と実行のテスト](../crates/yu-core/tests/script_rows/attached.rs)
では関連型を次の呼び出しの受け手やキーに使う場合も検査する。

[§6.1](../spec/06-roles.md) の関連行を使うと、同じ関数を通して
純粋な実装と操作を要求する実装を呼び分けられる。
次の例で整数のキーを渡すと、`pick` は右の値を返す。
真偽値のキーを渡すと、どちらを返すかを `ask::get` で問い合わせる。

```yuami
act ask:
    our get: () -> bool
role Pick 'container 'key:
    type value
    type effects
    our container.pick: 'key -> [effects] value
struct duo 'a {left:'a, right:'a} with:
    impl Pick bool:
        type value = 'a
        type effects = '[ask]
        our p.pick i = if ask::get(): p.left else: p.right
    impl Pick int:
        type value = 'a
        type effects = []
        our p.pick i = p.right
our at x k = x.pick k
my pair () = duo {left:4, right:5}
our pure () = at (pair()) 1
our work () = at (pair()) false
our run (a:[ask] int) = catch a: ask::get(), k -> k true + k false
(pure(), run (work()))
```

```text
at: 'a -> 'b -> ['e] 'c where 'a: Pick('b, value = 'c, effects = 'e)
pure: () -> int
work: () -> [ask] int
run: int ['r[ask]] -> ['r] int
```

`at` の `'e` は辞書を選んだ時点で決まる。
`run` は継続を `true` と `false` で再開し、二つの値を足す。結果は `(5, 9)` になる。
`type effects = '[ask]` は `type effects = [ask]` とも書ける。
署名で `'key [effects] -> value` と書くと、捕捉許可が辞書に依存するためエラーになる。

[型と実行のテスト](../crates/yu-core/tests/script_rows/method_bodies.rs) は
独立した `impl` と `with:` 内の `impl`、複数の method での行の共有、
呼び出しごとの捕捉、使われない実装の検査を含む。
現在この経路で扱うのは、構造体と primitive のキーを入力とし、
値の関連型を一つ持つ role である。辞書には空行、型引数のない effect の列、
または `where` で要求した辞書の関連行を登録できる。

[§6.3](../spec/06-roles.md) の `impl` の `where` では、受け手の型引数に
別の辞書を要求できる。次の `wrapper` は中身の辞書から値の型と行を受け取る。

```yuami
act ask:
    our get: () -> int
role Pick 'c 'k:
    type value
    type effects
    our c.pick: 'k -> [effects] value
struct inner {x:int} with:
    impl Pick int:
        type value = int
        type effects = [ask]
        our p.pick i = ask::get() + p.x + i
struct wrapper 'a {x:'a}
impl Pick (wrapper 'a) int where 'a: Pick(int, value='v, effects='e):
    type value = 'v
    type effects = 'e
    our p.pick i = p.x.pick i
our wrap x = (wrapper {x:x}).pick 1
our run n = wrap (wrapper {x:inner {x:n}})
catch run 7: ask::get(), k -> k 4 + k 5
```

`wrap` の入力が未知の間は `Pick(wrapper 'a, int, value = 'b, effects = 'e)`
を公開型に残す。`run` では `wrapper` を二段たどって `inner` の辞書を選び、
`int -> [ask] int` と推論する。再開の結果は `12` と `13` で、合計は `25` になる。

[条件付き実装のテスト](../crates/yu-core/tests/script_rows/prerequisites.rs)
には、複数の条件、別の role からの引き継ぎ、許可のない境界での転送を含む。
たとえば二つの辞書に同じ `value='v` を要求するには、次のように書く。

```yu
struct duo 'a 'b {one:'a, two:'b}
impl Pick (duo 'p 'q) int where Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='f):
    type value='v
    type effects='f
    our x.pick k=x.two.pick k
```

両方の `value` が `int` で、行がそれぞれ `[a]` と `[b]` の場合、この
`pick` の結果は `[b] int` になる。最初の辞書の `value` が `str` なら、
その method を呼ばなくても等式が成立しないため拒否する。条件の順序は問わない。
型引数が複数の field に現れる場合は、各 field から下界を集める。同じ引数に
`box int` と `box float` が与えられた場合、共変な `box` の構築値を
`box float` に揃えてから等式を検査する。

二つの条件で同じ関連行を要求するには、両方の `effects` に同じ変数を書く。

```yu
impl Pick (duo 'p 'q) int where Pick('p,int,value='v,effects='e), 'q: Pick(int,value='v,effects='e):
    type value='v
    type effects='e
    our x.pick k=x.two.pick k
```

両方が `[b]` なら、`x.two` の method を使い、結果の行は `[b]` となる。
片方が `[a]` なら、呼ばない側の宣言も含めて等式を満たせず、具体化時に型エラーとなる。
操作の順序や重複は問わない。条件で閉じた行を指定する場合は
`'p: Pick(int, effects='[b])` や `'p: Pick(int, effects='[])` と書く。
[関連行のテスト](../crates/yu-core/tests/script_rows/prerequisites/rows.rs)
では、異なる role 間の等式、同じ辞書内の複数の関連行、再開と保護も扱う。

条件のキーには primitive または受け手と異なる head の型変数を使える。
例えば次の実装は、呼び出し時の引数を使わず、保存しておいたキーを渡す。

```yu
struct keyed 'c 'k {key:'k, inner:'c}
impl Pick (keyed 'p 'q) int where 'p: Pick('q, value='v, effects='e):
    type value='v
    type effects='e
    our x.pick i=x.inner.pick x.key
our at x k=(keyed {key:k,inner:x}).pick 1
```

`at` は `Pick(keyed('a, 'b), int, value = 'c, effects = 'e)` を残す。
`'b` が決まると、同じ `'a` でもキーごとに `value` と `effects` が決まる。
[入力と行のテスト](../crates/yu-core/tests/script_rows/prerequisites/inputs.rs) では
`int` のキーで `[a]`、`bool` のキーで `[b]` となる。`compose` で計算を受け取った側が
引数を使わない場合、`'e?` によってこれらの操作が追加されることはない。
同じ構造体を返す条件分岐では、両枝から型引数の下界を集め、選んだ枝の値を渡す。
例えば `int` と `float` のキーが合流すれば、どちらの枝でも `float` の辞書を選ぶ。
キーの式だけで分岐しても同じであり、辞書に渡すときに必要な値の変換を行う。

`catch` の各腕が同じ構造体を返す場合も、結果をそのまま method の受け手にできる。
上の `inner` と `keyed` を使うと、次のように書ける。

```yuami
my choose (z:[ask] _) = catch z:
    ask::get(), k -> keyed {key:5,inner:inner {x:7}}
    x -> keyed {key:x,inner:inner {x:x}}
our read () = (choose (ask::get())).pick 1
catch read (): ask::get(), k -> k 4 + k 5
```

`choose` は最初の要求を捕捉し、キー 5 と値 7 を返す。`pick` が発行した要求は
外側に届く。`read` の型は `() -> [ask] int` となり、二度の再開で 16 と 17 を得る。
合計は 33 になる。`choose 8` に替えると、通常終了の腕でキーと値がともに 8 となり、
合計は 41 になる。[受け渡しのテスト](../crates/yu-core/tests/script_rows/prerequisites/inputs/handlers.rs)
では、二度の再開で得た値を両方使う場合や、再設置した handler の結果を組み直す場合も扱う。

条件の受け手は head の型変数一つ、具体化後のキーは primitive に限る。
閉じた関連行には型引数のない親を使える。一般の構造型を入力にする場合は未対応。

同じ辞書の method から自分自身や別の method を呼び出せる。次の例では
再帰の底で `ask::get()` を一度だけ呼ぶ。

```yuami
act ask:
    our get: () -> int
role Step 'c 'k:
    type value
    type effects
    our c.walk: 'k -> [effects] value
struct counter {n:int} with:
    impl Step int:
        type value = int
        type effects = [ask]
        our p.walk i = if i == 0: ask::get() else: p.walk (i - 1) + i
our go c i = c.walk i
our work (n:int) = go (counter {n:7}) n
catch work 5: ask::get(), k -> k 4 + k 5
```

`work` の型は `int -> [ask] int` となる。どちらの再開でも
`1 + 2 + 3 + 4 + 5` が加わり、結果は `19 + 20 = 39` となる。
[再帰のテスト](../crates/yu-core/tests/script_rows/recursive_methods.rs)
では、呼び出し境界で保護した場合に外側の handler へ届くことも検査する。
再帰中の受け手と引数は同じ配置で表せる必要がある。同じ本体への末尾呼び出しで
フレームを再利用できる場合はループになる。相互再帰や戻り先がある呼び出しは
実行時の深さ制限を受ける。

[§3c.3](../spec/03c-control.md#L51) の label のうち、束縛先が静的に決まる
`sub` と整数範囲の `for` に対応する。次の例では `'done.return` が両方の
ループを抜け、`say` が `(2, 1)` を表示する。

```yuami
say: sub 'done:
    for 'outer i in 1..5:
        for j in 1..5:
            if i == 1: next 'outer
            if j == 1: 'done.return (i, j)
    (0, 0)
```

`last`、`next`、`redo` はそれぞれループの終了、次の要素への移動、同じ要素での
本体の再実行を行う。label を値として持ち出すことはできる。
スコープを出た後で、持ち出した label の操作を呼び出すと静的エラーになる。
別の同名の label があっても操作の行き先は変わらない。

[§3c.5](../spec/03c-control.md#L126) の `case` では、腕の集合を一つの関数に
変換する。次の例の `'count.again` は、同じ集合に新しい引数を渡す。
`again 'count (n - 1)` とも書ける。再帰呼び出しが戻ってから加算し、55 を表示する。

```yuami
my total = case 'count 10:
    0 -> 0
    n -> n + 'count.again (n - 1)
say total
```

整数のリテラルと閉区間・片側の範囲、真偽値、名前、`_` を扱う。
ガードのない腕だけで網羅性を検査する。実行時はソースの順に照合し、
パターンが合ったときだけガードを評価する。整数パターンがあるときは
再帰呼び出しの引数にも整数を要求する。腕はスカラー式に限る。
外側の腕で束縛した値を内側の再帰関数に持ち込む処理は未対応。

[§3b.6](../spec/03b-patterns.md#L144) の `p | q as x` は選択全体に `x` を束縛する。
左右は同じ名前の集合を束縛し、最初に一致した側の値で一度だけガードを評価する。
次の例では左側が一致して `x = 1` となり、ガードが偽なので次の腕の `0` を返す。

```yuami
case (1, 2):
    (x, _) | (_, x) if x == 2 -> x
    _ -> 0
```

ラベルを付けない場合は、内側の `case` から外側の腕の値も参照できる。
タプルやレコードでは、複数の腕に分かれた真偽値と整数区間の網羅性も調べる。
文字列や積全体の選択、腕ごとに異なりうる既定値へのテストは、この分割に使わない。
[script_choice.rs](../crates/yu-core/tests/script_choice.rs) に文字列の捕捉を含む例がある。

ブロックなどの特殊化が必要な場合も、外部の値を取り込まない単引数の
スカラー関数は通常の推論器に渡せる。未使用の関数もこの範囲では検査する。
たとえば次の二つの関数は一つの強連結成分になり、実行時に互いを呼び出す。

```yuami
my even n = if n == 0: true else: odd (n - 1)
my odd n = if n == 0: false else: even (n - 1)
say: even 10000
```

この経路は `my` で定義された名前の重複がない関数に限る。レコードや
コールバックの特殊化が必要な関数などは適用時に本体を展開する。
行推論の対象外にある未使用の関数や選択されなかったシンボルの `case` 腕、
一般の再帰、任意の本体を持つ `impl Fold`、参照とその handler を一緒に返す形、一般の `labeled` とその暗黙変換、
`catch` の `again`、モジュール全体の検査には未対応。
[Lean の検証範囲](../lean/Fresh/Coverage.md) は別に記載している。
