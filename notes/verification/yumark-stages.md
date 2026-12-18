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

## 再開時のレジスタの複製（2026-12-18）

`3c30e455e3` を基準に、上の変更後の原稿を固定し、通常のスクリプト VM を比較した。
検討したのは、捕捉から再開までに一部しか書き換えない action の保存費用である。
上の測定と今回とでは CPU の割当てと負荷が異なるため、今回の比較には今回の基準値を使う。

### どこで複製が起きていたか

別行式 100 個の原稿で、旧版の `Snapshot::take` に一時的な出力を加え、
コピー元の開始位置と長さを記録した。全 6,966,358 スロットのうち、
採番で 45,414 × 100、数式組版で 24,228 × 100、計 6,964,200 スロットを保存していた。
これは保存時の延べ個数で、復元時の複製は含まない。最初の書込みで全体を保存する
試作でも同じ個数になった。行内式と別行式を一つずつ組む別の動作確認で、
どちらの範囲にも再開の前に書込みがあることを確認した。最終版での複製数は未計測。

[VM の保存処理](../../crates/yu-core/src/recursive/branch/vm/handlers/locals.rs)は、
連続した領域を一つだけ監視する。幅を n、再開までに変更する相異なる位置の数を k とする。
書込みごとに一つの範囲を比較し、範囲内ではハッシュ表に最初の値だけを保存する。
操作ごとに期待定数時間、保存と復元に必要な値の数は通常 O(k)。
次の捕捉と競合するとき、全幅を書き換えるとき、分岐の巻き戻しが必要な再開や
サーバーの処理を複数の応答に分けるときは O(n) で全体を保存する。
離れた二領域を持つ action は従来どおり最初から両方を保存する。
[Lean の対応範囲](../../lean/PRODUCTS.md)と[任意回の再開の補題](../../lean/Yulang/DeferredRegisters.lean)を参照。

### 計測

Linux x86-64（WSL2）、Intel Core i7-12700、rustc 1.100.1、release。
前節の STIX Two Math と原ノ味明朝を使用。70,457 バイト、式 100 個。
`old_bin` は `3c30e455e3` で同じビルド手順により作った `math_pdf` のコピー。
以下は両バイナリを用意した後、通常実行各一回から追試する手順である。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
taskset -c 4 python3 -B tools/census/yumark_stages.py "$bin" \
  "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)" \
  --baseline-binary "$old_bin"
```

今回の実測では、旧版と最初の試作でコピー数を調べた二回を事前実行に充てた
（合わせて約 1.4 秒）。`--warm-pdf` に旧版の PDF を渡し、計数用の出力を外した
旧版と最終版を CPU 4 で旧新・新旧・旧新の順に各三回測定した。
最終版専用の事前実行はない。計測は 3.12 秒、事前実行込みで計八回、約 4.5 秒。
すべての PDF は 9,564 バイトで一致した。中央値と最小〜最大をミリ秒で示す。

| 工程 | 旧 | 新 |
| --- | ---: | ---: |
| コンパイル | 334.169（333.003〜353.918） | 337.484（318.318〜360.309） |
| Yulang 実行 | 221.152（213.625〜223.169） | 80.889（78.605〜82.092） |
| 解放 | 15.956（15.751〜17.330） | 16.151（15.337〜16.301） |
| 全計測区間の合計 | 578.478（571.857〜598.327） | 439.012（423.662〜464.152） |
| 実時間 | 584.344（577.223〜610.763） | 445.348（429.425〜469.243） |

この原稿で Yulang 実行の中央値は 63.4%、プロセス全体の中央値は 23.8% 短縮した。
コンパイルと解放には明瞭な差がない。監視する領域の大半を書き換える場合は
記録の費用が増える。別の原稿、差分更新、ほかの VM 負荷での時間は未測定。

### 動作の検算

`cargo test --locked -j 4 -p yu-core --features syntax --lib --test junction --test script_handler_state --test script_handlers --test script_poly --test script_resumed_hygiene --test script_queue -- --test-threads=3`
で 301 件が通過。計測用の既存の 11 件は既定どおり対象外。
[VM の検査](../../crates/yu-core/src/recursive/branch/vm/handlers/locals/tests.rs)は
4 位置への書込み、再開、競合する捕捉からなる長さ 4 の 1,296 通りを逐次比較し、
分岐の巻き戻し、複数出力の組み込み関数、サーバーの応答の分岐も個別に扱う。

`tools/census/` の `yumark_article.py --jlreq`、`yumark_math_pdf.py`、
`yumark_equations.py`、`yumark_fonts.py` が通過。一段・二段の和文論文は
それぞれ旧版と PDF、HTML の両方がバイト単位で一致した。

## 文書片の組み立てとリストの型伝播（2026-12-18）

`e23d822498` の別行式 100 個に対し、コンパイル中に生じる二つの処理を減らした。
事前に `gprofng` で採った標本では、式の展開、リストの型伝播と
`recursive::branch::compile` が見えた。個々の関数の標本数は少ない。

- [論文テンプレート](yumark-math-script.yu)は文字列、行内式、別行式、引用参照を
  一要素のリストに入れ、書体を先頭から読み直して原稿位置の印を付けていた。
  `span` のリストでは各項目が独立した列になり、両端への印の連結も列ごとに展開される。
  `located_one` は一度読んだ書体を用い、印の有無に応じて一要素か三要素のリストを直接作る。
  段落の開始を追加する箇所では、開始の印を原稿範囲の外に置く。
  形の分からない既存の文書片では先頭の検査を保つ。
- `59e52db924` の[リスト推論](../../crates/yu-core/src/effect/nominal/syntax/script/centers.rs)は、
  型を伝える辺を一つの配列に置く。各位置は未訪問なら先頭の添字、訪問後なら固定した型を保持する。
  逆順に辺を追加して従来の巡回順を保つ。直接のリスト転送数の 4 倍以内のレジスタ数なら
  添字で引き、それを超えるときは疎な表を使う。弱い束縛を介する辺も両方向にたどる。
  この閾値は初期化費用を抑える実装上の選択で、最適値は未測定。

[LocatedSpans.preserve](../../lean/Yulang/LocatedSpans.lean) は文書片を作る計算と
後続の処理を任意に取り、印を付けた列、状態、出力、失敗の保存を示す。
[PackedCenterEdges](../../lean/Yulang/PackedCenterEdges.lean) は、スカラーと一般化可能な
空リストへの辺を除いた後の任意の転送グラフを扱う。隣接列を重複と順序を含めて保存し、
初期要求数＋辺数の 2 倍の取り出し予算で `Fresh.ScriptCenters.solve` と結果が一致し、
固定した型の全要求と辺上の等式を満たす割当てがある場合に限って成功する。
Rust の実装では予算による打ち切りを行わない。辺の抽出、Rust のメモリ操作、
Yulang ソース全体からの対応はこの証明の範囲外。
`lake build --wfail`、`lake env lean --trust=0 Audit.lean`、CI の実行例 24 本が通った。
追加した監査対象の公理は `propext`、`Quot.sound`、`Classical.choice` の範囲内。

### 測定

Linux x86-64、Core i7-12700、CPU 4、rustc 1.100.1、release。
STIX Two Math と原ノ味明朝を使用。本文は同一でヘッダー込みの入力は
旧 70,457 バイト、新 70,891 バイト。各版で対応するバイナリとテンプレートを使った。

```sh
# old_bin は e23d822498、bin は変更後。両方とも上記と同じ release ビルド。
tmp=$(mktemp -d)
git show e23d822498:notes/verification/yumark-math-script.yu > "$tmp/old.yu"
taskset -c 4 python3 -B tools/census/yumark_stages.py "$bin" \
  "$(kpsewhich STIXTwoMath-Regular.otf)" "$(kpsewhich HaranoAjiMincho-Regular.otf)" \
  --baseline-template "$tmp/old.yu" --baseline-binary "$old_bin"
```

実測では旧版の事前実行にプロファイル収集を含め、新版の事前実行とも PDF を照合した。
上のコマンドに `--warm-pdf` で旧版の PDF を渡し、旧新、新旧、旧新の順で比較。
事前実行 0.55 秒と 0.48 秒、比較 2.71 秒、計 8 回。すべての PDF が 9,564 バイトで一致。
各欄は中央値（最小〜最大）、単位はミリ秒。

| 工程 | 旧 | 新 |
| --- | ---: | ---: |
| コンパイル | 356.115（353.208〜444.100） | 307.376（250.272〜312.263） |
| Yulang 実行 | 82.931（80.916〜95.749） | 83.858（80.396〜90.915） |
| 解放 | 17.529（16.475〜18.613） | 10.968（10.335〜12.114） |
| 全計測区間の合計 | 460.438（460.247〜566.498） | 406.441（351.878〜423.358） |
| 実時間 | 465.746（465.636〜572.890） | 411.740（357.521〜430.696） |

コンパイルの中央値は 13.7%、実時間は 11.6% 短縮した。実行には明瞭な差がない。
別のビルドが並走していた。二つの変更の個別の寄与、別種の原稿の速度、規模による変化は未測定。

### 回帰

Rust の検査では 3 位置に 4 本の辺を張る全 6,561 通りに孤立点を加え、
密・疎の両表を従来の隣接列と照合した。次のテストは 1,132 件が通過し、
計測用の 12 件は既定どおり対象外。Core CI の 3 検査も通過した。

```sh
cargo test --locked -j4 -p yu-core --features syntax --lib \
  --test script_weak --test script_lists --test script_list_view --test script_list_ports \
  --test script_incremental --test script_docs --test script_handler_state --test script_handlers \
  --test script_rows --test script_poly --test union_numbers --test list_builder --test list_program \
  -- --test-threads=3
```

`tools/census/yumark_*.py` の `article --jlreq`、`links`、`mixed_pdf`、`fonts`、`ink`、
`math_pdf`、`equations`、`annotations`、`ams`、`journal`、`spread`、`pages`、
`bibliography` が通過。一段・二段の和文論文は旧版と PDF がバイト単位で一致した。
テンプレートが 434 バイト長くなったため、本文先頭からの相対位置に直して
HTML の各 31 範囲と PDF の原稿対応の各 940 件を比較した。
本文、位置を補正した HTML、原稿範囲と紙面上の配置がすべて一致した。

## 100 式から 1 式を変更して PDF を再生成する時間（2026-12-18）

`fd8f9265a1` に差分更新を追加した同じ release バイナリで、
[原稿更新の検査](../../tools/census/yumark_session.py)を実行した。
Linux x86-64（WSL2）、Core i7-12700、CPU 4、rustc 1.100.1。
STIX Two Math と原ノ味明朝を使用した。回帰検査では原ノ味角ゴシックも使用する。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --example math_pdf
bin="${CARGO_TARGET_DIR:-target}/release/examples/math_pdf"
math=$(kpsewhich STIXTwoMath-Regular.otf)
body=$(kpsewhich HaranoAjiMincho-Regular.otf)
other=$(kpsewhich HaranoAjiGothic-Medium.otf)
python3 -B tools/census/yumark_session.py "$bin" "$math" "$body" "$other"
timeout 120 taskset -c 4 python3 -B tools/census/yumark_session.py \
  "$bin" "$math" "$body" "$other" --measure
```

### 何を比較したか

原稿は 70,891 バイト。別行式 `$$x^2+1$$` 100 個のうち、先頭から 51 個目を
`y^2+1`、`x^2+2`、`y^2+2` に順に変更した。各版を同じファイルに保存し、
通常起動と既存セッションの処理順を交互に入れ替えた。双方とも `--timings --map --flow`。
更新ごとに PDF が前回から変わり、同じ版の二方式で PDF 全バイトと位置対応の JSON が一致した。
3 回ともコードと 99 段落を再利用した。計測は各方式で初回 1 回を除外し 3 回を採用。
実行器の起動は計 5 回（単発 4 とセッション 1）、組版は計 8 回、計測コマンド全体で 2.27 秒。

単位は ms、中央値と最小〜最大。単発の経過時間はプロセス起動から終了まで、
更新では `build` 送信から JSON 一行受信まで。どちらもファイルの保存と結果の比較を除く。
更新では初回の待ち時間やセッション終了時の解放を含めない。
工程別の中央値の和は経過時間の中央値と一致するとは限らない。

| 工程 | 単発 | 更新 |
| --- | ---: | ---: |
| 経過時間 | 356.645（349.882〜358.321） | 134.602（131.333〜147.578） |
| コンパイル | 245.617（234.614〜246.605） | 31.399（30.767〜33.189） |
| Yulang 実行 | 91.426（89.458〜93.109） | 99.839（94.686〜107.764） |
| 行分割と再利用の判定 | 0.053（0.053〜0.065） | 0.780（0.776〜2.202） |
| 改ページ | 0.012（0.012〜0.012） | 0.014（0.013〜0.018） |
| 描画 | 0.529（0.507〜0.562） | 0.552（0.550〜0.608） |
| PDF の確定 | 0.776（0.751〜0.817） | 0.666（0.500〜0.801） |

経過時間は約 62% 短くなった。主な差はコンパイルである。再利用に成功しても
全文の解析、描画計画の照合、入力の更新が残る。書体のバイト列を比較し、各段落に対して
候補を高々 2 件調べる。段落比較の費用は内容の長さに依存する。保持するのは 1 世代の
コード、書体、段落入力と行・字形のデータである。長い段落の効果や長時間のメモリ量は未測定。
この原稿では各段落が独立した数式一つで、行の再計算が安く、書体照合を含む再利用の方が高い。
実行時間も増えている。数式の計算や利用者の効果は毎回実行し、ページ配置と PDF を作り直す。
原稿全体の更新が編集量に比例するという主張や、他の環境での速度の保証は含まない。

### 正しさの照合

- `--measure` なしで 18 版を順次検査した。本文・数式の変更、同一版、先頭挿入と削除、
  同名ファイルの書体交換、ページ参照の移動、先頭のコードの編集を含む。
  未定義名と幅超過は単発と同じ診断を返し、直前の PDF を保った。9 頁から 10 頁へ移り
  9 頁へ戻る二つの更新でそれぞれ 8 段落を再利用した。別の 2 版は `--map` なしで
  読み込むモジュールだけを変更し、再コンパイルした出力を単発と照合した。
- `script_incremental` では `say` の実行回数、名前解決の失敗からの復帰、辞書の重複、
  本体だけの変更、移動した位置、数式中のプログラムの変更を通常のコンパイルと照合した。
- 直前の Rust 回帰コマンドを `--features syntax,pdf` とし `--test typeset --test script_modules` を
  加えた 1,206 件、上記の Yumark 13 組、Core CI の 3 検査が通過。Rust の 12 件は既定で対象外。
  和文論文の一段・二段の PDF と HTML は `fd8f9265a1` の出力とバイト単位で一致した。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
  Lean CI の実行例 24 本が通過。[再利用の核](../../lean/Yulang/ManuscriptEdits.lean)の
  `rebuild_eq` が依存する公理は `propext` と `Quot.sound`。
