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
