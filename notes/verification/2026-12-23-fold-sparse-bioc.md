# 空リストを初期値にした fold と疎行列の検査

## 畳み込みの初期値

[§4b.1](../../spec/04b-arrays.md) の裸の `[]` と要素型の不変性、[§4.7](../../spec/04-types.md)
の一般化の範囲を保つ。[§3c.1](../../spec/03c-control.md) の走査では、初期値と各段の戻り値が
次の段の引数になる。要素が一つもなくても、初期値を保存する場所の形は必要になる。

[FoldColumns](../../lean/Yulang/FoldColumns.lean) は要素型の解決後の列配置を扱う。
宣言を識別する番号と順序付きのフィールドを持つ積、タプル、任意の深さのリストを組み合わせる。
`pack_nil` で、レイアウトだけから空の列を準備できることを示す。
`pack_append` と `pack_fold` は、列ごとの連結を繰り返した結果と、行を集めてから列に分けた結果を結ぶ。
`fold_encoded` は、コールバックの各段が表現の変換と可換という仮定の下で、
モナド上の畳み込みの前後に変換を移動できるという条件付きの主張である。
[先頭の扱い](../../lean/Yulang/NestedColumns.lean) は `specializeFirst` に従う。
制約グラフから配置を求める Rust 全体や、個々のコールバックの変換との対応は証明に含まない。

Rust では型制約を解いたグラフから、リスト・タプル・名前付き構造体の列配置を取り出す。
リストの要素型が宣言済みの閉じた積なら宣言の識別子を照合する。タプルの幅は
リストが何段あっても値を供給する辺に沿って保持する。
本体の制約が解けても外向きの型スキームに射影できない場合がある。その場合も本体の列配置は
直接の実行に使える。未解決の候補、プレビュー、失敗した型検査からは配置を取り出さない。
部分適用で初期値と関数が別の式に現れるときは、最後の引数の位置と関数の引数の位置を使う。
引数やクロージャから実行時の表現を得る場合も、実際にその値が流れる経路に限る。
空リストに対する添字アクセスで要素を試しに読む処理はない。

未決定のまま残る場合に限り、走査の先頭と残りを分ける。先頭のある分岐で一段進み、
空の分岐では初期値を返す。範囲の両端を評価する回数と、`Fold` が定める訪問順は変えない。
注釈で固定したリストや配列の種類は変更しない。

```yulang
struct obs {id:int,values:list int}
my step acc i = acc+[obs {id:i,values:[i,i+1]}]
my xs = (0..<3).fold [] step
say: xs[2].values
```

結果は `[2, 3]`。従来の [初期値の注釈に関する制約](2026-12-23-bioc-pcatools.md#今回の範囲外)
のうち、この `fold` の例を解消した。後続の文から決まる可変変数は[トップレベルの空リスト](#トップレベルの空リスト)で扱う。

[回帰テスト](../../crates/yu-core/tests/script_nested_columns.rs)では、名前付き関数、部分適用、
外側の値やタプルの要素を使う関数、読み戻し、ゼロ回、評価順・回数、誤った宣言の拒否を検査した。
`390fee8c78` の `Fold.map` と範囲の処理にも合わせ、名前付きの列を `fold` と `map` の間で
渡すテストを加えた。呼び出し回数を複合代入で数える。

## 疎な測定行列と分割読み出し

[BiocSparse](../../lean/Yulang/BiocSparse.lean) で、列ごとの非ゼロ要素を平らに保持する表現と、
分割読み出しで行う計算の要点を切り分ける。

- `endpoints` と `slice` は、列長の累積和を隣り合う二つのポインタにしたときの両端と列の取り出しを扱う。空の列も含む。
- `drop_zero`・`combine`・`reorder` は、可換環で座標とベクトルの積を各行に足すとき、
  ゼロを省き、重複座標をまとめ、順序を替えても結果を保つことを扱う。
- `zero_offsets` は暗黙のゼロに由来する偏差平方和の項を有理数上で求める。
  `rotate` は正規化した一回の平面回転が内積への寄与を保つこと、
  `gram_append`・`gram_reduce`・`gram_blocks` は行交換、単位回転、ゼロ行の除去で
  各ブロックを更新するという仮定の下で、最後の状態と入力全体の列間内積の一致を扱う。
  `projection` は原点と残差に分けた中心化と射影の関係を述べる。

いずれも添字や厳密な代数の等式である。浮動小数点での等値、反復法の収束や誤差限界、入出力の実装は含まない。

## 圧縮列と Matrix Market の照合

[手引きと例](../../examples/bioc/sparse.md)に公開関数と、各操作でどの軸の領域が必要になるかを記した。
実行時は Yulang のみを使う。次の独立した照合には R とパッケージを別途用意する。

```sh
cargo test --locked -p yu-core --features syntax --test script_stats -- bioc_sparse:: --test-threads=2
cargo build --locked -p yu-core --features syntax --bin yulang
out=${CARGO_TARGET_DIR:-target}
python3 -B tools/bioc/compare_sparse.py "$out/debug/yulang"
```

- [公開 API のテスト](../../crates/yu-core/tests/script_stats/bioc_sparse.rs) 12 件。空の軸、行の繰り返し、
  非正規のポインタ、非有限値、三角部分の向き、桁落ち、浮動小数点数の両端を含む。
  9,007,199,254,741,001 行の例は非ゼロ要素 3 個に対する照合であり、その行数の密行列を扱う計測ではない。
- [照合用プログラム](../../tools/bioc/compare_sparse.py) と [参照計算](../../tools/bioc/reference_sparse.R)
  を R 4.5.2、Matrix 1.7.4、SparseArray 1.6.2、sparseMatrixStats 1.18.0 で実行した。
  11 × 8 の合成データでポインタ・行位置・非ゼロ値、位置の選択、転置、非ゼロ数、積・和・連結、
  行・列の集計 30 通りを比較した。整数は一致、数値は相対 `2e-10` または絶対 `2e-12` 以内。
- Matrix の `writeMM` で実際に書いた通常の数値・対称・位置のみ・空の 4 ファイルを Yulang が読み、
  転置して保存し、`readMM` で戻した行列の形と全要素が R の転置結果に一致した。
  最小の正の非正規化数、最大の有限値、1 の近傍の隣接する 2 数などでも R 側の一致を確認した。

## 遅延行列と分解の照合

[行列の分割と変換](../../examples/bioc/sources.md)、[分解](../../examples/bioc/decomposition.md)、
[PCAtools 形式の入力](../../examples/bioc/pcatools.md)を追加した。実行時に R は使わない。

```sh
out=${CARGO_TARGET_DIR:-target}
cargo build --locked -p yu-core --features syntax --bin yulang
python3 -B tools/bioc/compare.py "$out/debug/yulang"
python3 -B tools/bioc/compare_sources.py "$out/debug/yulang"
```

- [読み出しの回帰](../../crates/yu-core/tests/script_stats/bioc_sources.rs) 9 件と
  [分解の回帰](../../crates/yu-core/tests/script_stats/bioc_singular.rs) 7 件を実行した。
  前者では `fold_col_blocks 2 [] collect` と `fold_row_blocks 2 [] collect` に
  リストを持つ構造体を集める。空の行・列、複数の遅延操作、学習時の中心の保持、
  列数不一致や不正な尺度も検査した。後者では特異値だけの場合とベクトルも求めた場合の一致、ゼロ行列、
  打ち切り、ID での射影、フィルター後の成分数を事前検査する場合などを扱った。
- [比較プログラム](../../tools/bioc/compare_sources.py) と
  [参照計算](../../tools/bioc/reference_sources.R) は BiocSingular 1.22.0、ScaledMatrix 1.14.0、
  DelayedArray 0.32.0 の合成データ 10 組を使う。うち 3 組は幅を 1、3、64 に変えた。
  SVD 16 件で特異値、値のみの経路、左右の直交性、成分の寄与と復元を調べた。
  PCA 14 件で標準偏差、全体に対する百分率、負荷量、得点、学習に使わない 3 行の射影を調べた。
  同じ特異値を持つ部分はまとめて射影行列を比較した。零空間は任意の基底を許す。
  有限な数値について相対 `2e-10` または絶対 `2e-12` 以内を確認した。
- 二乗がゼロに丸まる小さい列では、列の最大絶対値で割ってから長さを求める。
  微小な列と別の列との回転には長さの比と正規化した内積を使う。
  元の列に比べて独立な方向が残っているときは、その向きを保つ。
  非正規化数の刻みで符号だけが反転した階数 1 の例を回帰に残した。
  これらは具体例での確認で、すべての行列の収束や相対精度を保証するものではない。
  入力の全要素に同じ係数を掛けるときに表現可能な範囲から外れる成分は失われ得る。
- 追加で NumPy 2.3.5 の `linalg.svd` と合成行列 50 組を比較した。
  乱数の種は 13410。縦長・横長・正方の整数行列、外積、階数 2 以下の積、
  列ごとの尺度の違い、対角行列、二乗が非正規化数の範囲を下回る列を含めた。
  復元の最大絶対誤差を入力の最大絶対値と 1 の大きい方で割った値、特異値に対する
  同様の誤差、左右の直交性のずれ、分割幅 1 と 3 の特異値のずれの最大は `4.11e-15` 以下だった。

### 縦長と横長の入力

次の 4 列は互いに直交し、各列の非ゼロ要素数は 16,000。
幅 63 の縦長の入力と幅 127 の転置で特異値 4 個が一致した。
`[4,3,2,1]` の各要素と `√16000` の積に対する相対誤差は最大 `1.04e-14` 以下だった。

```yulang
use std::bioc::singular::*
use std::bioc::delayed::*
my a = delayed 64000 4: \i j ->
    if not (i < j*16000) and (i < (j+1)*16000): 1.0*(j+1)
    else: 0.0
say: singular_values(block_size=63,a)
say: singular_values(block_size=127,a.delayed_transpose)
```

入力の長い軸全体を並べずに特異値を計算する経路の検査である。両軸が同時に大きい場合、
短い軸の長さを q とすると q × q の三角因子が必要になる。
両方の特異ベクトルや主成分得点を要求した場合はその出力の領域も必要になる。

## 注釈と複数の読み出し元

[BiocAlignment](../../lean/Yulang/BiocAlignment.lean) の `collect` は
測定・行・列の順で、選んだ位置だけを読む。位置の列は空や置換を含む。
`collect_reindex` は選択を各読み出しの引数へ移せること、
`collect_congr` は選択した位置で二つの読み出し関数が同じ計算をするなら
全体でも同じ計算になることを述べる。いずれも添字が既に解決された後で、
モナド則を満たす効果についての主張である。ID の照合、範囲の検査、任意のコールバックの
評価器の正しさまでは含まない。Yulang では既存の関数、構造体、メソッドでこの読み出しを組み立てる。

[公開モジュールの回帰](../../crates/yu-core/tests/script_stats/bioc_views.rs)では
範囲外の読み出しや未選択の測定にエラーを置き、ID や形の参照、選択、結合、PCA の各操作を検査した。
測定番号と二つの座標から値を作る例で、三軸を並べ替えた結果も検査した。
読み出し関数の型は[§4 の関数フィールド](../../spec/04-types.md)に従って純粋な行としている。
[StoredArrows.store](../../lean/Yulang/StoredArrows.lean) は格納する値が宣言された型の
部分型であることを前提にする。`invoke` で使えるのはその型の戻り行だけである。
格納を行う関数に別の関数を渡すときも、この前提を満たす必要がある。
[§5](../../spec/05-effects.md) に従い、戻り行を省いた矢印の段で外から見える効果が
具体的に分かれば格納を拒否する。呼び出し済みの段で既に起きた効果はここに含めない。

[関数フィールドの回帰](../../crates/yu-core/tests/script_rows/stored_arrows.rs)と
[行列を介した回帰](../../crates/yu-core/tests/script_stats/bioc_views.rs)で、
先に解決された構造体の構築関数を後続の呼び出しで特殊化する場合も検査した。
外側の式全体が型スキームを持たないとき、構築関数の宣言を調べただけでは
実引数の効果が分からないため、格納時に具体的な関数の矢印の行を独立に調べる。
未適用の段で許可された名前だけを引き、残った具体的な効果があれば拒否する。
既に渡した引数そのものが関数なら、後の段で使った場合に限ってその効果が流れる。
読み出し元の変数の参照、関数の部分適用、メソッド経由で保持した関数を含めた。
読み出しの中に閉じた変数の更新、別の段の効果、許可した効果を拒否しない例も検査した。

この検査では格納ごとに小さな制約グラフを作る。閉じ込めた関数の参照を作業リストでたどり、
同じ格納先の候補を共有する。グラフの展開上限、参照先を一つに決められない変数、
分解した引数、型スキームのない再帰などにより行を再構成できなければ、ここから新たな判定は返さない。
あらゆる関数の純粋性を判定できることや、実装と核との対応を証明したものではない。

### R と同じ入力での照合

`tools/bioc/compare.py` と `reference.R` を R 4.5.2 で実行した。
PCAtools 2.26.0 の 19 例に対し、密行列とブロックに分けた疎行列で結果を照合した。
直交性、別の列への射影、成分の選択、並べ替え、注釈の対応を含む。
SummarizedExperiment 1.36.0、SingleCellExperiment 1.28.1、MultiAssayExperiment 1.32.0 と
軸の選択や結合の結果を照合し、疎行列と遅延行列を同じ実験に入れる例も含めた。
MatrixGenerics 1.18.1、matrixStats 1.5.0、DelayedMatrixStats 1.28.1 などを使った
密行列 30 通りと遅延行列 30 通りの集計、両方向のブロック分割、整数区間 9 例と連長表現も照合した。
入力はいずれも合成した数値・ラベル・区間である。R オブジェクトの直列化や S4 の互換性は扱わない。

## トップレベルの空リスト

§3c.6 の参照の中心は、初期化、読み出し、更新の間で変わらない。
`unpack_pack` はリストの境界が各段で空の行の数と位置を保ち、列から全行を読み戻せることを示す。
`read_updates` は空から行の組を順に追記した後の読み出しを扱う。
列は同じレイアウトで作られたものに限る。任意の壊れたバッファや、異なるレイアウトの間の変換は扱わない。

トップレベルの文はそれぞれ独立に検査される。そのままでは後続の使用箇所から
`my $xs = []` で確保する列の形を決められない。そこで未固定のセルに限り、
同じ字句スコープの連続する文から、局所ブロックと同じ制約を作る。
既に確保したセルのうち格納形式が分かる一つの場所を指すものは、別名でも同じポートを使う。
計算中に出会った局所変数や、呼び出し先の選択はここでは採用しない。
連続する宣言はまとめて扱い、処理した位置を越えてから次のグラフを作る。
後続の処理の型を解けない場合は、そのグラフを破棄し、範囲を二分しながら独立に解ける前半を調べる。
実際の更新の検査と診断は通常どおりソース順に行う。

```yulang
struct obs {id:int,values:list int}
my step acc i = acc+[obs {id:i,values:[i,i+1]}]
my $xs = []
my &buf = &xs
&buf = (0..<3).fold $buf step
say: $xs[2].values
```

モジュールを取り込んだ場合も、`my` で束縛した `$xs` と `&xs` の名前を同じ位置に対応させる。
`for` 文も同じ順に扱う。公開する名前の規則は変えない。
[差分検査](../../crates/yu-core/tests/script_incremental.rs)では更新の式だけを書き換え、
タプル・二重のリスト・整数・元のタプルの順で、一括検査と型と実行結果を照合した。

### 呼び出し先の型をあらかじめ取り出せない場合

[ブロック集計の例](../../examples/bioc/sources.md)のように、型を特殊化してから
関数の戻り値の形が分かる場合がある。セルのグラフから閉じた形を取れず、
注釈のない空のリストが残ったときに限り、同じソースから独立に一度だけ変換を試す。
最初の具体的な書き込みまで空リストのまま読み、書き込む値が列に分かれていればその形を記録する。
同じ場所の宣言でも特殊化ごとに区別し、スカラーの分も順番を保つ。
この処理にはスクリプトの変換が最大で一回余分にかかる。

この段階では実行用のプログラムを作らない。式の実行、増分キャッシュの更新、テストの依存関係の追記を行わない。
変換に失敗した場合の途中結果も使わない。取り出した形で空の格納場所を用意した後、
実際の読み書きの型、注釈、効果は改めて検査する。先行する読み出しの型と合わない書き込みは拒否する。
解決済みの核に新しい演算や型変換は加えない。

[遅延行列の検査](../../crates/yu-core/tests/script_stats/bioc_sources.rs)では
0 ブロックと 3 ブロックで更新回数がそれぞれ 0 と 3 になる例、同じ関数で整数・タプル・
リストを蓄える例、先行する注釈と矛盾する例も確認した。
この最後の検査で発生していた debug ビルドのスタック超過は、引数の適用と式の変換で
再帰中に保持する一時領域を減らして対処した。検査用スレッドのスタックサイズを変えていない。

## Lean の検査

`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
[CI の実行例](../../.github/workflows/lean.yml) 24 件を実行した。
`FoldColumns` の 6 件、`BiocSparse` の 11 件、`BiocAlignment` の追加 2 件に表示された依存公理は
`propext`・`Classical.choice`・`Quot.sound` の範囲内だった。
上で明示した解決済みの表現、ブロック更新の仮定と厳密な演算の範囲に限る。

## 構築と読み出しを含む一例の費用

追加の検査で同じ宣言を調べ直す費用を見るため、[複数の測定の例](../../examples/bioc/views.yu)
を CLI で実行した。2 行 4 列で、2 枚の測定、選択、1 成分の PCA、新しい列への射影を含む。
入力サイズを変えた解析や行列演算だけの比較は行っていない。
Linux x86_64、Core i7-12700、rustc 1.100.1、同じ作業場所で
`cargo build -j 2 --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf`
を使用した。実行はリポジトリのルートから `yulang examples/bioc/views.yu`。

`d2a0564593` の行列ビューを含む版を A、セルの推論・関数フィールドの検査を加えた
`9b663f8e4f` を B とした。両版を 1 回ずつ準備実行後、BA、AB、BA の順で 3 組。
Python の `subprocess.check_output` で全標準出力の一致を確認し、呼び出しの前後に
`time.monotonic()` と `resource.getrusage(resource.RUSAGE_CHILDREN)` の差を取った。
準備を含め 8 起動、計 2.896 秒。単位は秒。

| 版 | 経過時間の中央値 | 最小〜最大 | CPU 時間の中央値 | 最小〜最大 |
| --- | ---: | ---: | ---: | ---: |
| A | 0.321 | 0.287〜0.346 | 0.319 | 0.284〜0.342 |
| B | 0.369 | 0.343〜0.387 | 0.366 | 0.334〜0.384 |

この例の経過時間の中央値は約 0.048 秒増えた。初期化とコンパイル、実行を含み、
標本は少なく、範囲に重なりがある。個別の変更の費用を分離できる計測ではない。
この後の `8a00d9cd35` で、同じラムダの自由変数を探す構文木の走査を 1 回の変換内で共有した。
保持するのは要求されたラムダごとの構文上の参照先トークン。値、型、効果の判定は共有しない。
最終版での時間差は未計測。

## 統合した版での検査

`390fee8c78` からの実装 `8a00d9cd35` を対象に、`cargo fmt --check`、
`cargo xtask check-graph`、`cargo check --locked --workspace` が通った。
Rust の検査は `cargo test --locked -p yu-core --features syntax` で対象を指定した。
ターゲット名とテスト名の組を数え、重複を除くと 2,091 件が通った。
既定で無効な差分編集の計測 `paired_edits` 1 件を実行していない。
全ワークスペースの全テストを実行した件数ではない。

| 対象 | 成功 |
| --- | ---: |
| `script_rows` | 856 |
| `cli_cps`、`cps_runtime`、`script_resumed_hygiene` | 340 |
| `script_nested_columns`、`script_modules`、`script_incremental`、`script_file`、`script_file_at`、`script_surface` | 172 |
| `callbacks`、`calls`、`cli_test_runner`、`effect`、`enum_syntax`、`role_demand`、`script_casts`、`script_operation_callbacks`、`union_roles` | 86 |
| 下記のコレクション・ハンドラ関連 14 ターゲット | 338 |
| `--lib` の `::lists::`、`bundled_mark_trees_match_standard_parse` | 39 |
| `--release --features syntax,pdf` の `script_stats` と `script_nested_columns` | 288 + 28 |

```text
script_file_chunks union_index script_arrays script_choice script_list_ports script_list_view
script_lists script_patterns script_text script_reference_annotations script_float_rows
script_nested_columns script_handler_state script_handlers
```

`script_nested_columns` の 28 件は 3 回含まれる。
`script_stats` には `bioc` 14 件、`bioc_sparse` 12 件、`bioc_sources` 9 件、
`bioc_singular` 7 件、`bioc_views` 8 件が含まれる。

### 手引きと実行環境

- [Bioconductor の手引き](../../tools/bioc/check_guide.py)で 14 モジュールの
  公開関数 230 個と型・role 24 個、本文 19 例、実行ファイル 9 本、描画例を検査した。
  [統計の手引き](../../tools/stats/check_guide.py)は 76 モジュールの公開値 1,105 個、
  型・role 133 個と 130 例。`tools/stats/check_figures.py` で描画コマンドの一致、
  4 文書の PDF 計 5 ページと SVG 14 枚を検査した。
- `yu-playground` を `wasm32-unknown-unknown` 向けに release ビルドし、
  16 MiB のスタック、wasm-bindgen 0.2.130、Node.js 26.14.0 を使用した。
  [出力の比較](../../tools/stats/compare-wasm.mjs)では `run` と `rerun` の
  標準出力を CLI の出力と照合した。Bioconductor の 101 本は手引き 30 本と
  R との照合用に生成した 71 本。ほかに一般統計の例 55 本、本稿 3 本、
  [軸の向きのメモ](../ideas/2026-12-23-bioc-pca-orientation.md)、列ブロックの
  直接の畳み込みと 2 度の追記を検査した。計 162 本で両方の出力が一致した。ブラウザの UI 操作は含まない。
- 正常な例と不正な例を交互に渡し、CLI と Wasm で受理・拒否が揃うことを確認した。
  先行する型注釈との矛盾、外の変数の更新、関数を包んだ変換での出力を含む。
  拒否した例は標準出力が空で、正しいソースに戻した後の出力も同じだった。

次のコマンドでは `out` を Cargo のビルド先、`checks` を空の作業ディレクトリとする。
R パッケージを用意した環境でリポジトリのルートから実行する。

```sh
checks=$(mktemp -d)
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
python3 -B tools/bioc/check_guide.py "$cli" --write-yu "$checks/guide"
for ref in compare compare_sparse compare_sources
do
    python3 -B "tools/bioc/$ref.py" "$cli" --write-yu "$checks/programs"
done
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$checks/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg" "$checks"/guide/*.yu "$checks"/programs/*.yu
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg"
```

### 公開先の変更との統合

上記の費用を調べた時点の A、B、ラムダの走査を共有した版に対応する変更は、
`a3ae82b3f7` からの履歴では順に `2e4bb4a2c0`、`aeff3bfedd`、`bbff950678` になる。
土台が異なるため、上表の時間は統合前の記録として扱う。

`c3f3d76c02` の名前付きハンドラと型注釈付きセルの修正を合わせた。
ハンドラの各適用で得たセルの参照先と列配置を、その適用の外に残さない。
`460c3f412f` の回帰では、別々の `nondet::list` から同じ `fold []` を呼び、
空の入力、タプルの列、入れ子のリストの結果を照合した。

統合後に上記の整形、依存関係、ワークスペースの検査と同じ 34 ターゲットの Rust 検査を実行した。
`script_nested_columns` は上流の 1 件とこの回帰を含めて 30 件、`script_stats` は 288 件。
全対象で重複を除き 2,093 件が成功し、`paired_edits` は引き続き対象外とした。
両方の手引き、PDF と SVG、64,000 行 4 列とその転置の照合も再実行した。
