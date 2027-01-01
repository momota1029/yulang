# 値ポート発行と制約の入口

調査対象は `9bfdfa942a5f7d3253d12921233c4c5d3f157758` である。
既存の呼出し位置と具体化の[計測器](../../2027-01-01-symbolic-values/profile/instrument.py)を利用し、
発行時の通し番号を Port に付け、グラフを複製する際には同じ番号を引き継ぐ。
このため計測用の Port は通常より大きくなる。時間とメモリは比較しない。
ポートの発行数はヒープ確保回数や最大生存数とは異なる。

## 再現

リポジトリのルートで次を実行する。D はこのファイルと同じディレクトリとする。
一時的なソースと専用の target は終了時に削除する。
`check`、`build.log`、`events.gz` は照合用であり、記録表には含めない。

```bash
(
    set -eu
    out=$(mktemp -d)
    trap 'rm -r -- "$out"' EXIT
    bash "$D/reproduce.sh" "$out/observed"
    for name in inputs ports origins coverage solve bounds by-helper; do
        cmp "$D/$name.csv" "$out/observed/$name.csv"
    done
)
```

対象は統計・生物情報の例 3 本、番号付きの例 23 本、tools/script-time の 4 本、生成した 13 本。
同じプロセスで Prelude::standard() を一度作り、各入力について
`check_at(text, Some(path), false)` を一度実行する。
デバッグビルドで、失敗した試行、仮検査、既定値の解き直しも含める。
再現中に read.py が入力ごとの発行数、具体化回数、solve と check_bounds の
各回数と延べポート数を[先の計数](../../2027-01-01-structural-cut/final.csv)と照合する。

## 結果

43 入力で 153 か所から 567,306 件を発行した。
うち stationarity、regression、pcatools の 3 本で 530,083 件を占める。
残る 40 本の合計は 37,223 件。表の入力数は 1 件以上の発行があった本数とする。
位置は syntax/script/rows/ からの相対位置である。

| 呼出し位置 | 発行 | 入力数 | 残る 40 本の発行 | solve 到達 | check_bounds 到達 |
| --- | ---: | ---: | ---: | ---: | ---: |
| graph.rs:697 literal | 101,406 | 43 | 7,470 | 82,826 | 85,839 |
| graph.rs:1032 arrow | 77,099 | 38 | 4,463 | 61,909 | 63,967 |
| stored.rs:461 value | 51,000 | 41 | 4,028 | 44,162 | 45,421 |
| graph/lists.rs:1456 リスト | 42,078 | 21 | 713 | 33,598 | 34,731 |
| graph/width.rs:86 積の子 | 41,551 | 22 | 4,753 | 0 | 37,981 |
| graph.rs:805 演算の結果 | 22,412 | 38 | 2,421 | 19,588 | 20,251 |
| graph.rs:2138 バリアント | 20,843 | 18 | 889 | 17,859 | 18,617 |
| graph.rs:1180 矢印補完の引数 | 18,504 | 21 | 569 | 8,457 | 16,959 |
| graph.rs:1181 矢印補完の結果 | 18,504 | 21 | 569 | 8,457 | 16,959 |

具体化 26,329 回の内側で発行したのは初回 65,704 件、反復 135,114 件である。
この分類は上表と重なる。例えば literal の内訳には、出力の構築 36,760 件と、
number 経由 20,828 件がある。後者のうち solve 入口で観測した 17,296 件には
全て dispatch の直接参照があり、11,198 件は出辺だけ、6,098 件は辺なしだった。

| 境界 | 呼出し | 延べ件数 | 通し番号数 | 葉 | 上下限なしの葉 | さらに辺なし | さらに用途ビットなし |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| solve | 10,000 | 415,932 | 401,364 | 247,264 | 127,158 | 18,109 | 554 |
| check_bounds | 14,854 | 914,000 | 487,193 | 267,228 | 82,582 | 9,523 | 1,511 |

両境界で観測した発行番号が 401,364 件、check_bounds のみで 85,829 件、
どちらにも達しなかった番号が 80,113 件あった。境界の後で発行した子もあるため、
未到達分から破棄された試行の件数は求められない。

## 読み方

* inputs.csv は入力ごとの総数、ports.csv は Graph::port の直接の呼出し位置。
  位置の行と列が固定リビジョンの `port(` に一致することを照合する。
  origins.csv は literal、arrow、value 等を経由した場合に外側の呼出し位置でも分ける。
  first / repeat は各入力内で同一の Scheme キャッシュを開く初回 / 再度の内側。
  outside は開いている間以外。never / known は literal に渡された下限が
  NEVER かそれ以外かを示す。出力型を開く際にも literal を使う。
  output_0、output_1、output_2 は start_output の依存元が 0、1、2 以上の場合。
* coverage.csv は位置ごとに発行した入力の本数と、3 本と残る 40 本の内訳を示す。
  neither / solve_only / bounds_only / both は発行番号を観測できた境界で分ける。
* solve.csv は Graph::solve 入口の pending、bounds.csv は Graph::check_bounds 入口の
  before について数える。by-helper.csv は同じ分類を外側の呼出し位置でも分ける。
  observations は複製先での再観測も含む延べ数、first はその境界で初めて見た通し番号の数。
  両境界は独立に集計してあり、同じ試行の前後とは限らない。境界に達しない番号もある。
  残りの分類はその境界での初出時のみ。仮検査が初出なら first_probe、
  選択用の検査が初出なら first_decision にも入る。
* 形は矢印、積、リスト、バリアント、葉の順で一つを選ぶ。
  none / lower / upper / both は上下限の有無で、top も下限ありに含める。
  入出次数は記録された辺の重複込み。isolated は両側なし、start は出辺のみ、
  end は入辺のみ。両側がある場合、linear は各 1 本、fork は出辺のみ複数、
  join は入辺のみ複数、mixed は両側複数。矢印の引数・結果や積の子という参照は
  ここでいう辺とは別である。
* free は上下限のない葉、free_isolated はさらに辺なし、free_unmarked はさらに
  この計測器の用途ビットが全て 0。lower_start / lower_linear は上限と top がなく
  NEVER 以外の下限がある葉のうち、対応する次数のもの。
  domain 以降の用途ビットは重複する。構造の親からの参照、公開位置、辞書、既定値、
  列、表現、診断、束縛やポート上の属性など、survey.rs の直接参照だけが対象。
  発行した変数を共有できることや、検査を省けることまでは示さない。
