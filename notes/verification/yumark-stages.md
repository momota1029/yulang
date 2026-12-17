# Yumark の別行式 100 個を組む時間

2026-12-17。基準は `e7c91be49` のテンプレートに計測を加えた版。
[計画の段階 0](../plan/yumark.md) として、コンパイラと組版器のどちらを
先に詳しく測るかを判断する。原稿は 52,941 バイト、独立した `$$x^2+1$$` を
100 回書く。同じ形の式が並ぶ場合に限る。各工程で扱う原稿と出力の量は
式数にほぼ比例すると見込むが、1 サイズの測定から実行時間の計算量は推定しない。

Linux x86-64、Intel Core i7-12700、release、Latin Modern Math と IPAex 明朝。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
python3 -B tools/census/yumark_stages.py "$bin" "$(kpsewhich latinmodern-math.otf)" \
  /usr/share/fonts/opentype/ipaexfont-mincho/ipaexm.ttf
```

各回とも独立したプロセスで最初から組む。通常の出力を一回作り、続く三回は
`--timings --flow` で標準エラーに出した区間時間を測った。
四回の PDF はいずれも 10,266 バイトでバイト列が一致した。次の値はミリ秒。
合計は各実行内の区間の和から求めた。起動、最終解放と計測情報の表示は含まない。

```text
100 formulas, 52941 bytes, 10266 PDF bytes
1 plain + 3 timed renders in 7.56 s, identical output
stage          median ms     min ms     max ms
math_fonts         0.474      0.468      0.545
input              0.045      0.045      0.054
prelude            1.754      1.727      2.063
compile         1305.310   1304.060   1662.506
execute          163.516    157.373    197.641
references         0.020      0.019      0.022
cleanup           60.790     58.813     63.434
scene              0.240      0.238      0.306
body_fonts         1.788      1.639      1.807
lines              0.112      0.092      0.126
pagination         0.015      0.015      0.015
drawing            0.545      0.523      0.564
pdf                0.456      0.431      0.478
write              0.063      0.043      0.073
total           1531.773   1528.984   1929.493
```

`compile` は構文解析、推論とコード生成を含む。`execute` は Yulang の評価、
数式の箱の計算、描画命令の生成を含む。`references` は文字列の復号と文献処理、
`cleanup` はコンパイル済みのプログラム等を解放して呼出し元に戻るまで。
`scene` は参照先の索引と段落の構築、`body_fonts` は本文書体の読込みと準備、
`lines` は字形の選択と行分割、`pagination` は段とページの決定である。
`drawing` は宛先の確定からページの描画まで、`pdf` は PDF の確定とその関数から戻るまで、
`write` はファイルの書込みを含む。既定では時計を読まない。

試行時は他のビルドが並行し、最初の四回は合計 18.53 秒、計測した総時間の中央値は
3,723 ms（3,708〜5,718 ms）。文献処理と解放を合計していたため区間を分け、
同じ入力で上表の四回を実行した。計八回、計 26.09 秒。二回の測定の差を速度改善と解釈しない。
両方でコンパイルが支配的だった。次は原稿の一文字編集でテンプレートのどこまでが
再コンパイルされるかを調べる。差分実行、大きさによる変化、異なる式の混在は未測定。

## 数式の組版処理を共有した場合（2026-12-18）

`75922868d9` の `math_pdf` 一つに、同コミットのテンプレートと
[変更後のテンプレート](yumark-math-script.yu)をそれぞれ渡した。本文は両方とも
`$$x^2+1$$` と空行の繰り返し 100 個。ヘッダー込みで旧 69,294 バイト、新 70,457 バイト。
上の 12 月 17 日の記録とはテンプレートも書体も異なる。

旧版のプロファイルで `Driver::emit_expression` と `recursive::branch::compile` の
比重が高かった。行内、揃え位置の左右、複数行などの呼出し箇所に大きな
MathML 処理が展開される。今回は各箇所に小さな要求を置き、その処理本体を
一つの腕にまとめた。コード生成量と解放時間の削減が、実行時の要求と再開の追加費用に
見合うかを調べた。式を組む回数は変わらず、各回に引数と応答の組の構築と、
継続を保存・復元する費用が加わる。式の結果や描画番号は再利用しない。
[処理と証明の範囲](../design/yumark-typesetting.md)も参照。

Linux x86-64（WSL2）、Intel Core i7-12700、rustc 1.100.1、release。
数式は STIX Two Math、本文は原ノ味明朝。次の手順では各版の通常実行一回を
ウォームアップにしてから、旧新・新旧・旧新の順に三組を計測する。
`--flow` の各回でプロセスを起動して終了させ、全 PDF のバイト列を照合する。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
tmp=$(mktemp -d)
git show 75922868d9:notes/verification/yumark-math-script.yu > "$tmp/old.yu"
python3 -B tools/census/yumark_stages.py "$bin" "$(kpsewhich STIXTwoMath-Regular.otf)" \
  "$(kpsewhich HaranoAjiMincho-Regular.otf)" --baseline-template "$tmp/old.yu"
```

今回のウォームアップは事前に `gprofng collect app` の下で各版一回ずつ、
同じ入力と `--timings --flow` で実行した（収集時間 9.95 秒、0.84 秒）。
そのため上の計測には `--warm-pdf` で旧版の PDF を渡し、ウォームアップを重ねていない。
計測六回はプロファイラなしで 30.16 秒。計八回、約 41 秒。中央値と最小〜最大を
ミリ秒で示す。実時間は親から見た起動から終了までで、比較用の原稿作成と PDF 照合を除く。

| 工程 | 旧 | 新 |
| --- | ---: | ---: |
| コンパイル | 8812.249（7290.913〜9603.486） | 517.228（437.229〜599.260） |
| Yulang 実行 | 270.111（238.902〜288.588） | 361.518（231.382〜367.540） |
| 解放 | 300.220（264.080〜320.684） | 19.343（17.266〜22.756） |
| 全計測区間の合計 | 9408.878（7889.570〜10115.033） | 910.556（693.697〜994.762） |
| 実時間 | 9463.538（7922.544〜10156.990） | 915.884（698.131〜999.791） |

実時間の中央値の比は約 10.3 倍。実行部分は範囲が重なるものの、中央値は約 34% 増えた。
新しいプロファイルでは `Snapshot::take`、`Snapshot::restore` とスロットの複製が見える。
このうち追加した要求だけに掛かる費用は未分離。大きい原稿、編集時の差分、コンパイル済みの
実行を繰り返すときの優劣にはこの比を当てはめられない。

八回の PDF はすべて 9,564 バイトで一致した。別に、[和文論文](yumark-article/README.md)の
一段・二段の PDF はそれぞれ旧版とバイト単位で一致した。HTML は `data-source` を除いた
内容と、同属性が指す原稿のバイト列が両版で一致した（各 31 か所）。ヘッダーの長さが
変わるため原稿の絶対位置は変わる。`tools/census/yumark_math_pdf.py` で同じ式を二度
組んだときに、通常の `layout` 二回と描画ノード数、出力 PDF が一致することも検査する。
