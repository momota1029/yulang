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
のうち、この `fold` の例を解消した。後続の文から決まる可変変数は次節で扱う。

`5f1087b68f` からの作業時点の[回帰テスト](../../crates/yu-core/tests/script_nested_columns.rs) 20 件で、名前付き関数、部分適用、
外側の値やタプルの要素を使う関数、読み戻し、ゼロ回、評価順・回数、誤った宣言の拒否を検査した。
同じ debug ビルドで `script_rows` 848 件、`cli_cps`・`cps_runtime`・`script_resumed_hygiene`
336 件、下記の 14 ターゲット 330 件（上記の 20 件を含む）、`script_stats` の `bioc::` 14 件が通った。
いずれも `cargo test --locked -p yu-core --features syntax` に `--test` を指定して実行した。

`390fee8c78` で追加された `Fold.map` と範囲の処理に合わせ、名前付きの列を `fold` と `map` の間で
渡すテストを追加した。呼び出し回数を複合代入で数える。この時点で 21 件すべてを再実行した。

```text
script_file_chunks union_index script_arrays script_choice script_list_ports script_list_view
script_lists script_patterns script_text script_reference_annotations script_float_rows
script_nested_columns script_handler_state script_handlers
```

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

- [読み出しの回帰](../../crates/yu-core/tests/script_stats/bioc_sources.rs) 6 件と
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
外の可変変数を更新するコールバックが一部の呼び出しで通る現象を観察したが、
その振る舞いを前提とする検査や API は採用していない。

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

## Lean の検査

`lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
[CI の実行例](../../.github/workflows/lean.yml) 24 件を実行した。
`FoldColumns` の 6 件、`BiocSparse` の 11 件、`BiocAlignment` の追加 2 件に表示された依存公理は
`propext`・`Classical.choice`・`Quot.sound` の範囲内だった。
上で明示した解決済みの表現、ブロック更新の仮定と厳密な演算の範囲に限る。
