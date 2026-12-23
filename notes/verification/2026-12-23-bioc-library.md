# 統計ライブラリと行列計算の検査

基点は `899307b756`。行列の重み付き平均を直した版が `7a82097c15`、実行例とその検査は
`99eb27bab2`。さらに `da2d858e96` と `c1de0b0115` で 2 列の位置選択を共有した。
[以前の統合検査](2026-12-23-bioc-integrated.md)の後に増えた重み付き集計、欠損、差分、
行列の分割入出力、行・列の選択、標本抽出も含む。
`f9a739a794` 以降の 57 件を載せ直し、`git range-diff` で全件のパッチの一致を確認。
載せ直した時点の `f23d0506e0` のツリーは `68dddeb0e0` と `899307b756` の `git merge-tree --write-tree` の結果とも一致した。
[数値走査と QR 更新後の検査](#数値走査と-qr-更新後の検査)が直近の結果である。
以下では照合対象を区別するため、個別の比較に当時のコミットも記した。

## 共有の変更を取り込んだ版

`22b87fe686` に続く 6 件と `f23d0506e0..b4006e3284` を `git range-diff` で比較し、
6 件ともパッチが一致した。`ecca335ab8` のツリーは `9e00a5d626` で、
`git merge-tree --write-tree 22b87fe686 b4006e3284` の結果と一致した。
[検査した版の対応](#検査対象を特定するための対応)に、重み付き平均から記録までの 6 件を追記した。
`731f3d5852` で [Playground](../../web/playground/src/examples.ts) に
[欠損補完と主成分分析](../../examples/bioc/observed_pca.yu)を加えた。
`731f3d5852` の `lean/` は `da2d858e96` と一致する。`lib/std/bioc/`、
`lib/std/stats.yu`、`lib/std/stats/` は `c1de0b0115` と一致する。

`ecca335ab8` の CLI について、下記のビルド検査と `ordered_csc.yu` の出力比較を通し、
release で `script_stats` 370 件と下表のほかの 4 本を実行した。計 490 件が成功し、失敗・除外は 0。
`script_stats` の増分 3 件は共通位置の選択、配列の更新、コピー数を扱う。
[補完と射影](#3-列の並べ替えと全項目が欠けた地点)の検査は `3c843a569b` で
[比較プログラム](../../tools/bioc/compare_missing.py)と [R の参照計算](../../tools/bioc/reference_missing.R)に加えた。

## 横長のファイルと処理系の更新を合わせた検査

`ed495d0a30` に `22b87fe686..28430b4ee2` の 9 件を載せた。
`git range-diff` で `ed495d0a30..bd4cd4c4dc` と全件のパッチが一致した。
`bd4cd4c4dc` のツリーは `4b7499c988` で、`git merge-tree --write-tree ed495d0a30 28430b4ee2` の結果とも一致した。
この節の対象は、[列の変換](../../lean/Yulang/BiocFiles.lean)を `36154eb22f`、
[横長のファイルの分解](../../lib/std/bioc/file_pca.yu)を `530ca5143e` で加えた版である。

- [ビルドと回帰の手順](2026-12-23-bioc-integrated.md#ビルドと回帰)と `ordered_csc.yu` の出力比較が成功した。
  release で `script_stats` 370、`script_arrays` 29、`script_nested_columns` 33、
  `script_file_chunks` 54、`script_float_rows` 7 の計 493 件が成功し、失敗・除外は 0。
  先に絞って検査したファイル分解の 6 件もこの中に含む。
- 処理系では下記の 32 件が成功し、276 件はフィルタで除いた。
  [コピー数](#リストを連結するときのコピー)を調べた 32 本と、2 列の選択・重みの 5 本で
  `copied_items` が更新前と一致した。2 列の全件と半数を扱う 1 本は引き続き 11。
  [初期値と局所名](#型注釈の有無を分けて検査する)の結果・診断も同じだった。
- [Lean の手順](2026-12-23-bioc-integrated.md#lean-の範囲)でビルド 2,701 ジョブと実行例 24 本が成功した。
  `899307b756..f23d0506e0` と `ed495d0a30..530ca5143e` で `Audit.lean` に加えた 111 名を
  `--trust=0` で調べた。表示された公理は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。
  `BiocFiles.wide_column` は各値を元の単位に戻せるという仮定の下で、列の変換と順序を扱う。
  浮動小数点の丸め、QR の安定性、Rust 実装との対応はこの命題の範囲外である。

```sh
cargo test -j 2 --locked --release -p yu-core --features syntax,pdf --test cps_runtime -- \
    bounds:: fields:: grouped:: rectangular:: --test-threads=2
```

### 観測数より列数が多いとき

[ファイルの比較](../../tools/bioc/compare_files.py)で 9 観測、129 変数を行ごとに読み出し、
`rank=just 3`、`block_size=17`、中心化・標準化ありで検査した。下記の 8 組目の入力で
`ecca335ab8` と `bd4cd4c4dc` はともに比較器の 120 秒の上限に達した。
`530ca5143e` では 9×9 の三角行列に縮約し、同じファイル・同じ上限で NumPy との照合を通過した。
これは完走の確認で、所要時間の比は測っていない。
[必要な配列の大きさ](../../examples/bioc/files.md)は観測数 `n`、選択した列数 `p` に対し
横長のとき `O(np + n²)` となる。分割幅を小さくしても選択した全行を保持する。

- `(n,p,block_size)` を `(4,4,3) (7,31,4) (17,5,5) (19,8,7) (33,16,8) (16,33,9)`
  `(129,9,16) (9,129,17) (4097,8,4097)` の順に生成した。
  `np.random.default_rng(48221)` の `integers(-30,31,size=(n,p))` を float に変換し、
  `(i+2*j) mod 7 = 0` の位置を 0 にした。先頭から順に、無変換、`2*x+1e16` を中心化、
  `np.ldexp(x,np.linspace(-920,920,p,dtype=int))` を中心化・標準化する 3 条件を繰り返した。
- すべてランク 3 で、観測を行にする場合と特徴量を行にする場合の計 18 例を
  `compare` で照合した。標準偏差、寄与率、負荷量の直交性と部分空間、訓練時の得点、並べ替えた
  新しい表の得点は絶対・相対許容差ともに 2e-10 以内。観測が行の横長 3 例を除く 15 例は
  `ecca335ab8` の標準出力ともバイト単位で一致した。横長では演算順序が変わり、
  重なる特異値の基底も一意とは限らない。
- `--shapes` には別の乱数列による `wide_columns` を両向きで加えた。
  向きごとに 61 件、一時ファイル 2 件、近似分解 15 件の計 139 件が成功した。
  さらにランク 1 の 3 行（7、129、513 列）、最後の列が他の 2 列の線形結合である
  5×6、8×19、16×33 の表、±1.4e308 を使う 4×9 の表で、それぞれ分割幅を 3 通りに変えた。
  追加の 21 例も NumPy と一致した。
- [分割読み出しの例](../../examples/bioc/files.md#playground-で分割読み出しを試す)の
  3 行を `(1,2,…,p)` の −1、0、1 倍にして `p` を 17、129、1,024 とした。
  第 1 成分の標準偏差は `s = √(p(p+1)(2p+1)/6)`、寄与率 100、得点 `−s,0,s` と
  絶対・相対許容差 2e-12 で一致した。別の 4 列の例では、2 回目の読み出しで 3 行が
  2 行または 4 行に変わると `bioc: file row count changed` で停止した。

### ゼロに丸められる平方と残る特異値

中心化・標準化なしの 5×17 で、各行に 1 個だけ 2 の整数乗を入れた。列は
`(0,3,6,9,11)`、`(14,1,5,2,8)` の 2 通りで、ほかの値は 0。
指数の組 `(−1020,−900,−500,−48,0)`、`(0,−48,−500,−900,−1020)`、
`(−1074,−1022,−51,0,−557)`、`(0,0,0,−400,−400)` と分割幅 1、6、32 を組み合わせた。
直交する行の長さの降順が特異値、その半分が標準偏差である。
24 例で両者と得点列の長さを相対許容差 5e-14、絶対許容差 0 で照合した。
負荷量の直交性と、列順が逆の表の得点も照合した。

`d556e762d5` の[回帰](../../crates/yu-core/tests/script_file_chunks/bioc_files.rs)では
2×5 の直交する行を使った。分割幅 2 で最後の列に置いた `2^−1074` は二乗すると 0 になるが、
第 2 成分の特異値・標準偏差と最初の得点にはそのまま残り、負荷量は 1 になる。
`cargo fmt --check`、この 1 件と `script_file_chunks` 全 55 件が成功した。
テストだけを追加したので他の 4 本は直前の結果を用い、合計 494 件となる。

### ライブラリと Playground

`530ca5143e` の release 版で[数値照合の各項目](#入力を変えた数値照合)を再検査した。
ファイルが上記の 139 件に増え、欠損補完後の再射影には [12 例](#3-列の並べ替えと全項目が欠けた地点)を加えた。
ほかは表と同じ件数が成功した。統計の 12,760 件で同じ `SingularMatrixWarning` が 1 件出た。
[標本の順序](#標本の順序と乱数状態)の 655 組と区切り文字の 1,456 欄、
[2 列の選択](#2-列で同じ位置を残す)の 128 列・母分散 126 個・欠損位置を変えた 20 例も照合した。

[CLI と Wasm の比較手順](2026-12-23-bioc-integrated.md#playground-と-cli)で、
`Playground.run` と `rerun` の標準出力を CLI と照合した。
更新前後で共通の 331 本は各版で一致し、版をまたいでも標準出力のバイト列が一致した。
さらに横長の `read_chunk` の 3 本が加わり、新しい版では計 334 本が一致した。
件数は同じ入力を含む実行例の数である。

- [比較用の各スクリプト](#入力を変えた数値照合)の `--write-yu` で保存したものが
  記載順に 50、35、54、15、23、2、17、13、14、5 の計 228 本。
  標本抽出 7 本、2 列の選択 4 本、3 列の並べ替えを 1 通りずつ CSV から読む 12 本、
  乱数・再標本化・平行分析 9 本を合わせて 260 本。一般統計からローカルファイル不要の 55 本を加えた。
- 残る 16 本は `n` を 128、256、512、1,024、4,096 の各前後 1 を含む 15 通りと
  16,385 にした。`g = ⌊n/2⌋ − 1` とし、`x[i] = i−67` の位置 `g` と
  `y[i] = 0.5−3*x[i]` の位置 `g+2` が欠けるとき、対の全要素と順序を Python と照合した。
  同じ 2 か所だけ重み 0、値 `1e308` にして、ほかの重みを `1+(i mod 4)` とした
  `x` の母分散は分数から丸めた値と 1 ULP 以内だった。長さ `n` の 1 の列で、
  その 2 か所だけ `1e16` と `−1e16` にしたときの和と平均は `n−2` と `(n−2)/n` に一致した。

`web/playground` の作業コピーで `tsc --noEmit`、`vite build`、
[`node scripts/browser.mjs`](../../web/playground/scripts/browser.mjs) が成功した。
Chromium で内蔵の 27 例と検索・診断・中断・再実行・補完などを検査した。
[欠損補完と主成分分析](../../examples/bioc/observed_pca.yu)は開発サーバーとビルド後の両方で
「データ」から「主成分」「PCAtools」で検索し、ソースと表示結果を確認した。
ビルド後はこの例、疎行列、2 列の選択、重み付き平均、標本抽出、横長の 129 列の計 6 本で
ボタンと Ctrl+Enter の出力が CLI と一致した。重みの数が違う例の診断後にも、
修正して再実行すると母分散 0.25 が得られた。ブラウザで外部ファイルの読み書きは試していない。

## 数値走査と QR 更新後の検査

[走査と QR の更新](2026-12-23-numeric-traversals/verification.md)を含む `c0a2a9f884` に
`ed495d0a30..21a040941f` を載せ、
`git range-diff` で `c0a2a9f884..0432768ea1` と 13 件のパッチが一致した。
`0432768ea1` のツリーは `76fe06fd8a` で、`git merge-tree --write-tree c0a2a9f884 21a040941f` の
結果とも一致した。以下の検査では処理時間を比較していない。

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
  [通常版の release ビルド](2026-12-23-bioc-integrated.md#ビルドと回帰)と `ordered_csc.yu` の出力比較が成功した。
  先に[ファイル分解](../../crates/yu-core/tests/script_file_chunks/bioc_files.rs)の 7 件を実行した。
  続いて `script_stats` 370、`script_arrays` 29、`script_nested_columns` 33、
  `script_file_chunks` 55、`script_float_rows` 7 の計 494 件が成功した。失敗・除外は 0。
  `cps_runtime` は[上の 4 グループ](#横長のファイルと処理系の更新を合わせた検査)で 32 件が成功した。
- [両向きの表](#観測数より列数が多いとき)は 18 例すべてで、入力と標準出力が
  `530ca5143e` とバイト単位で一致した。追加 21 例と[特異値の 24 例](#ゼロに丸められる平方と残る特異値)、
  読み出しの間に行数が変わる 2 例も再検査した。`copied_items` は 37 本とも同じ値だった。
- `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と [Lean CI](../../.github/workflows/lean.yml) の
  実行例 24 本が成功した。前節で調べた 111 名の集合は変わらず、依存する公理も同じ範囲だった。
  `RegisterCalls.deferred_normalization` は公理に依存していない。
- 通常版で[数値照合](#入力を変えた数値照合)とブラウザの検査を再実行した。
  [直前の版](#ライブラリと-playground)と同じ件数が成功した。Wasm は 334 入力で
  `run` と `rerun` の両方が通常版と一致した。

### 通常版と JIT 版での再現手順

`old` は `530ca5143e` の通常版、`cli` と `jit` は `0432768ea1` で作った。
それぞれビルド後に `yulang` を退避し、3 変数に異なる絶対パスを指定した。
通常版は `--features syntax,pdf`。JIT 版のビルドと検査は次のとおり。

```sh
cargo build -j 2 --locked --release -p yu-core --features syntax,pdf,jit --bin yulang
YULANG_CACHE=off RUST_MIN_STACK=33554432 cargo test -j 2 --locked --release -p yu-core \
    --features syntax,pdf,jit --lib -- '::lanes::' 'branch::dense::' '::vm::sum::' 'vm::lists::dense::' --test-threads=2
python3 -B notes/verification/2026-12-23-numeric-traversals/equivalence.py "$old" "$cli" "$jit" --examples
```

- JIT を有効にしたライブラリの対象テストは 22 件が成功し、643 件をフィルタで除いた。
  JIT 版も `ordered_csc.yu` の出力が一致し、[統計の数値照合](#入力を変えた数値照合)は
  同じオプションで 12,760 件が成功した。通常版と同じ箇所で `SingularMatrixWarning` が 1 件出た。
- [出力と診断の比較器](2026-12-23-numeric-traversals/equivalence.py)で、キャッシュの共有と書き換え、
  統計の例 58 本、Bioc の例 12 本とファイルの 4 本、ガイド 131 本、メソッドの組 67 本、
  公開名の一括参照 1 本、走査やエラーの 15 例を検査した。3 版で比較した入力の
  終了コード・標準出力・標準エラー出力が一致した。
- [Playground との照合](#ライブラリと-playground)に使った 334 入力を JIT 版に渡した。
  標準出力は 3 版でバイト単位で一致した。JIT を有効にしても全演算が機械語に変換されるとは限らない。
  個別のループでの機械語の使用や速度は今回の検査では調べていない。
- 3 版とも[両向きの表](#観測数より列数が多いとき)の 18 例で出力の全バイトが一致した。
  JIT 版でも `compare_files.py` の `--shapes` を含む 139 件と、小さい特異値を含む 24 例を照合した。
  `compare_summaries.py` の 5,676 個、9,108 個、168 個もそれぞれ成功した。
- 3 版で[初期値と局所名](#型注釈の有無を分けて検査する)の 8 例、重みと 2 列の長さ・負の重み・
  非有限値の 4 例、母集団の大きさの上限を超える 2 例、項目の順と未登録名の 2 例、
  欠損を示す列数が異なる 1 例を同じ標準入力で調べた。正常終了 5 件とエラー 12 件で
  終了コード・標準出力・標準エラー出力が一致した。エラー前の出力や診断の位置も含めた。

## ビルドと回帰検査

`7a82097c15` では Linux x86_64、rustc 1.100.1 で[ビルドと回帰の手順](2026-12-23-bioc-integrated.md#ビルドと回帰)を実行した。
`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
CLI とライブラリ、`math_pdf` の release ビルドが成功した。
`tools/script-time/ordered_csc.yu` の標準出力も `ordered_csc.txt` と一致した。

| release テスト | 成功 |
| --- | ---: |
| `script_stats` | 367 |
| `script_arrays` | 29 |
| `script_nested_columns` | 33 |
| `script_file_chunks` | 51 |
| `script_float_rows` | 7 |
| 計 | 487 |

いずれも失敗・除外は 0。Rust の全ターゲットのテストは実行していない。

`da2d858e96` では Lean 4.35.0 を使い、`lean/` で `lake build --wfail`（2,701 ジョブ）、
`lake env lean --trust=0 Audit.lean`、[Lean CI](../../.github/workflows/lean.yml)の
実行例 24 本を `lake env lean --trust=0 --run` で検査した。
基点から[監査対象](../../lean/Audit.lean)に追加した 110 名を照合し、
表示された公理は `propext`、`Classical.choice`、`Quot.sound` の範囲だった。
主張は個別の命題の前提と結論の範囲に限る。Rust の実装と核の対応や、
浮動小数点を含む計算全体の正しさはこの監査の対象外である。

## 入力を変えた数値照合

[照合のコマンド](2026-12-23-bioc-integrated.md#ライブラリとの照合)と同じく、
リポジトリのルートから `7a82097c15` の release 版を使った。`checks` には空の作業ディレクトリを指定する。
入出力の比較と表の作図にはローカルファイルを使う。

```sh
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
checks=$(mktemp -d)
export YULANG_CACHE=off
python3 -B tools/bioc/check_exports.py
for check in check_guide check_methods compare compare_randomized compare_sources \
    compare_sparse compare_series compare_summaries compare_missing compare_intervals
do
    python3 -B "tools/bioc/$check.py" "$cli" --write-yu "$checks/$check"
done
python3 -B tools/bioc/compare_files.py "$cli" --shapes
python3 -B tools/bioc/compare_hdf5.py "$cli" --r
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
python3 -B tools/stats/compare.py "$cli" --r --r-packages --sklearn --arviz \
    --statsmodels --linearmodels --grid --mpmath
```

R 4.5.3、Python 3.14.4、NumPy 2.3.5、SciPy 1.18.1、pandas 3.0.6、
scikit-learn 1.10.0、statsmodels 0.15.0、linearmodels 7.1、arviz-stats 1.4.0、
mpmath 1.4.1、pypdf 6.9.2 を使用した。

| 照合対象 | 結果 |
| --- | --- |
| [公開名](../../tools/bioc/check_exports.py) | MatrixGenerics 1.22.0 の行・列関数 76 名を 72 メソッドに対応付けた。平均と合計には別名がある。PCAtools 2.22.4 は 13 名 |
| [Bioc ガイド](../../examples/bioc/README.md) | 23 モジュールの 410 関数、38 型・role、57 入力。メソッドは 304 名で 460 件 |
| [PCAtools](../../tools/bioc/compare.py) | 19 条件を密行列・圧縮列のブロック計算・特徴量ファイルで照合。再射影、直交性、成分の順序と単独選択、注釈も検査 |
| MatrixGenerics と区間 | 密行列と遅延行列で集計各 46 件、区間と連長圧縮で 9 件。別に [120 組の整数区間](../../tools/bioc/compare_intervals.py)で点集合・重なり・重み付きの被覆を照合 |
| [BiocSingular 1.26.1](../../tools/bioc/compare_sources.py) | DelayedArray 0.36.1、ScaledMatrix 1.18.0 で SVD 23 件、予測を含む PCA 21 件 |
| [近似法](../../tools/bioc/compare_randomized.py) | 15 条件で投影、部分空間、残差を検査。乱数で近似する場合に最適解との一致は仮定しない |
| [疎行列](../../tools/bioc/compare_sparse.py) | Matrix 1.7.6、sparseMatrixStats 1.22.0、SparseArray 1.10.10 で選択・積・結合と集計 46 件、Matrix Market |
| [累積値と差分](../../tools/bioc/compare_series.py) | R の累積値・差分・度数・グループ平均など 390 件。別に圧縮列の差分 66 件で値と格納位置を照合 |
| [欠損位置](../../tools/bioc/compare_missing.py) | MatrixGenerics と観測値の集計 432 件、Python と個数・選択・補完 84 件 |
| [ファイル PCA](../../tools/bioc/compare_files.py) | 両向きの入力、一時保存、近似法を含む 137 件 |
| [HDF5](../../tools/bioc/compare_hdf5.py) | 密行列 36 区画、疎行列 120 区画。h5py 3.16.0、HDF5 2.0.0、HDF5Array 1.38.0、rhdf5 2.54.1。HDF5 の変換は Python 側で実行 |
| [統計ガイド](../../examples/stats/README.md) | 76 モジュールの公開値 1,109、型・role 133、例 131 本。メソッド 804 件 |
| [統計の数値照合](../../tools/stats/compare.py) | R の追加パッケージと Python の各ライブラリ、格子点と高精度計算を含む 12,760 件 |
| [作図](../../tools/stats/check_figures.py) | 25 件と 7 件の作図メソッドの寸法と描画命令、原稿 5 本の PDF 計 6 ページと SVG 計 17 面 |

`statsmodels` の診断計算で、計画行列の階数が足りず推定係数が一意に定まらないという
`SingularMatrixWarning` が 1 件出た。比較から除外した項目はない。
R の公開名の対応だけから、引数の全組合せ、欠損値の表現、数値の完全一致は判断できない。
特に同じ値に異なる重みを与えた中央値では[元の順を保つ補間と R の違い](2026-12-23-bioc-missing.md#重み付きの数値照合と同値の順序)がある。

## 重み付き平均の再現と修正後の照合

[行・列の集計と重み](2026-12-23-bioc-summaries.md#行列の重み付き平均を一度だけ丸める)の
例に加え、[分数との比較](../../tools/bioc/compare_summaries.py)で平均にも同じ検査を適用した。
`f23d0506e0` の `gaps` の 3 行目は配列で 0.09883154819863696、
分数から丸めた値は 0.0988315481986368 で 11 ULP の差があった。
`7a82097c15` で各項の重みを個別に正規化せず、整数の積和を最後に割る形にそろえた。
既存の許容差は変更していない。

- 欠損なしの 5 組 86 行では、従来の 10 種に重み付き平均を加え、11 種 × 86 行 × 6 通りで 5,676 個を比較した。
  6 通りは配列・遅延行列・圧縮列の行方向と、転置した行列での列方向。
- [欠損を含む例](2026-12-23-bioc-missing.md#重み付きの数値照合と同値の順序)でも
  別々に抽出した値と重みから計算した 9,108 個を照合した。欠損位置を読み出すと停止する遅延行列を含む。
  どちらも参照値の `math.ulp` を単位として標準偏差は 4、ほかは 1 以内だった。
- [長い軸の分位点](2026-12-23-bioc-summaries.md#仮想的に長い軸の分位点)は
  `2^1074 + 1` までの長さで 168 個を照合し、厳密な分数から変換した binary64 の値と等しかった。

## 分割幅と別の観測の射影

[ファイルの比較](../../tools/bioc/compare_files.py)に加え、行数と列数が
1×256、256×2、3×127、127×3 の特徴量ファイルを別に作った。
位置 `(i,j)` の値を `(i+1)*(j+1)` とし、中心化あり、標準化なし、ランク 1 で
`block_size` を 1 と 64 に変えた。8 例とも `compare(..., features=True)` で
標準偏差、寄与率、負荷量の直交性と部分空間、訓練時の得点、再射影、行を逆順にした別の観測の予測を
NumPy と照合した。許容差は絶対・相対ともに 2e-10。

[補完と射影の例](../../examples/bioc/observed_pca.yu)では、平均の計算を A〜D に限定した。
`check_guide.py` で[表示結果](../../examples/bioc/missing.md#訓練時の補完値で別の地点を射影する)と比較した。
別に R で `colMeans(..., na.rm=TRUE)` と `prcomp` を使い、`predict` の入力は列名を保ち逆順にした。
負荷量の絶対値が最大の項を正としたとき、平均、寄与率、E〜G の得点が絶対誤差 1e-12 以内で一致した。

### 3 列の並べ替えと全項目が欠けた地点

2 列の交換は逆の置換と同じなので、3 列の巡回も含めて上の例の入力を変えた。
`level,drift,noise` の順で、`_` は CSV の空欄を表す。

| 表 | 地点の順 | 3 列の値 |
| --- | --- | --- |
| 訓練 | A〜G | `(0,2,1) (1,-2,_) (_,3,15) (5,_,4) (-2,3,8) (3,-8,-6) (1,3,7)` |
| 新しい地点 | H〜L | `(10,1,-7) (6,_,8) (2,-1,_) (_,3,11) (_,_,_)` |

`channels = [1,2,3]`、`rank=just 2`、`block_size=2` とした。
新しい表だけで列名と値を一緒に並べ替え、6 通りすべてを `scale=false` と `scale=true` で検査した。
R では列名を付け、訓練表の `colMeans(..., na.rm=TRUE)` で両表の空欄を埋めた。
`prcomp(..., center=TRUE, rank.=2)` の `scale.` を切り替え、`predict` には
常に `drift,noise,level` の列順で渡した。負荷量の内積により成分ごとの符号を合わせた。
12 例で訓練時の平均、並べ替えた補完値、全分散に対する寄与率、負荷量と得点が
[比較器](../../tools/bioc/compare.py)の許容差（相対 2e-10、絶対 2e-12）で一致した。
全項目が欠けた L は訓練時の平均に一致するため、理論上の得点は両成分とも 0 である。
実際の得点の絶対値は 3e-16 未満だった。

生成したスクリプトに誤りを入れ、照合で検出できることも確かめた。`match_keys` の引数を逆にすると
列順 `(2,3,1)` の補完値で、射影に訓練表の列名を渡すと `(1,3,2)` の得点で検査が失敗した。
得点だけ符号を逆にした例でも、列順 `(1,2,3)` で不一致を検出した。

## 標本の順序と乱数状態

[標本抽出の検査](../../tools/stats/check_columns.py)に加え、以下を単独でも比較した。
シードと添字は整数のまま照合した。

- `sample_indices` には 6 通りのシード（1、42、2147483646、15631、3934、138）を使った。
  標本数 `n` は 0、1、2、3、4、8、11、16、29、63、100、256。
  母集団の大きさは `n`、`n + 1`、`4*n + 1`、`4*n + 2`、`4*n + 3`、
  `6*n + 1`、`12*n + 42`、1024、8097 の重複を除いた値。
  計 630 組で、配列全体を作った Python の部分 Fisher–Yates 法と照合した。
  置換表を導入する前に保存した出力とも一致した。
- ほかに `2^30 + 5`、`2^31 − 3`、`2^31 − 2` で 0〜256 個を抽出した。
  シードは 1234567888。各回の置換を記録し、選択位置をそれ以前の置換に対して
  逆順にたどることで参照値を求めた。大きさ `10^32` から 0 件の例も含め、追加 25 組で一致。
  大きさ `2^31 − 1` と `10^21` から各 1 件を求めると `invalid population size` で停止した。
- `a3f6df9fe4` と比べた標準出力の検査では、4 シードの乱数と抽出、ブロックなど 12 通りの
  再標本化、4 形状の平行分析を合わせた 9 本が一致した。平行分析は 4×9、12×5、119×5、3×83 で
  `(3*i*j + j + j*j + 2*i) mod 37 − 11` を浮動小数点に変換した。
  `rank=just 2`、`remove_var=just 0.1`、シード 42 で 5 回並べ替えた。
- 表の読取りでは、Python の `csv` で作った 52×7 の表を 4 枚比較した。
  コンマとタブ、引用を全欄と必要な欄だけにする場合を組み合わせ、行末に CRLF・LF・CR が混在する。
  シード 511193 で二重引用符、改行、Unicode を含む文字列を作り、計 1,456 欄が一致した。

## 型注釈の有無を分けて検査する

[初期値の例](2026-12-23-streaming-bioc.md#初期値の型を決める位置)と
[局所関数名の例](2026-12-23-bioc-summaries.md#局所関数名と初期値を分けた再現例)を
それぞれ単独で実行した。空リストと組では注釈なしで `[x]` と `(true, 1)` を得た。
`just 1` では `Unsupported(MlArgument)`。初期値・関数に `opt int` を明記した
`[].fold x hold` でも同じ診断、直接呼び出しは `just 1` だった。
`next` という局所名を使う 2 例では `InconsistentTypes`、`step` に変えるとともに `[1]` になった。

[ファイルからの読み出し](../../lib/std/bioc/pcatools_file.yu)では
`fold_feature_rows key (start,[],[]) add file` を使い、文字列と数値を
蓄える補助関数 `push_name` と `push_spread` で型を指定した。
この検査では処理系の型推論規則は変更していない。

## 2 列で同じ位置を残す

[BiocMissing.visible、shared_indices、paired](../../lean/Yulang/BiocMissing.lean) で
`skip` を「左右のどちらかが欠けている」、または「正規化した重みが 0」と置く。
条件を満たす添字列を一度作ってから左右を別に読むと、
各位置で対を作ってから同じ条件で残すのと順序・対応が一致する。
最初に除く要素より前の位置はすべて残るため、以降の位置だけを選べばよい。
全件が有効なら、左右とも元の列をそのまま使える。
[Statistics.Weights.zeroMass](../../lean/Yulang/StatisticsWeights.lean) は
重み 0 の項が積和に寄与しないことを表す。実際の分散では中心化や
尺度の決定にも重み 0 の値を使わない。正規化と丸めの誤差はこの主張に含めない。

[対応する処理](../../lib/std/stats.yu)は `complete_pairs` と `weighted_pvariance` で共通の
`selected_pair` を使う。後者のうち重みの桁が大きく離れたときは従来どおり
整数の積を使う。以下の単独検査は `7a82097c15` の出力を保存して `c1de0b0115` と比べた。

- 3 行の左右の有無をそれぞれ 8 通り、計 64 通り変えて両列の値を確認した。
  列は `[2,-1,2]` と `[7,11,19]`。Python で両方とも有効な位置を選んだ 128 列と一致した。
- 3 つの重みを 0、0.5、2、5 から選び、すべてが 0 の場合を除いた。
  元の値は `[2,-4,12]` と、各項に `1e16` を加えた列。重み 0 の値を大きさ `1e308` の
  外れ値に置き換え、計 126 個の母分散を有理数での計算と相対誤差 3e-14 以内で照合した。
- 上の出力は両版でバイト単位でも一致した。[元の配列を更新する例](../../crates/yu-core/tests/script_stats.rs)
  も実行し、全行を選んだ場合、最終行または中央の行を除いた場合について、更新前の値が保たれた。
  空列の対からも空列の対が得られた。
- 長さ 0、1、2、257、513 の列で、最初の欠損が先頭・中央・末尾付近にある場合と
  欠損がない場合を合わせて 20 例検査した。左の欠損を位置 `g`、右を `2*g` とし、
  その位置が列の範囲外なら全件を残した。2 件以上の入力では、左の欠損だけを重み 0、
  残りを 1 とした母分散も Python の `statistics.pvariance` と相対誤差 1e-14 以内で一致した。

[コピー数の回帰](../../crates/yu-core/tests/script_stats/bioc_storage.rs)に追加した
`paired_columns_share_the_selection_without_copying_each_prefix` は、変更前の release 版では
出力が一致し、コピー数 163,082 で上限を超えた。全件を選ぶ場合と半数を選ぶ場合が
両関数に 1 例ずつある。変更後は 11 となり、同じ上限の検査が通った。
変更前の PDF 込みのデバッグビルドは 520 秒で打ち切ったため、この比較には使っていない。

`c1de0b0115` では `cargo fmt --check`、`cargo xtask check-graph` と
`cargo check --locked --workspace` が通った。先に対象を絞って実行したのは次の 2 本。
それぞれ 7 件と 4 件が成功し、コピー数の検査は両方に含まれる。

```sh
cargo test -j 2 --locked -p yu-core --features syntax --test script_stats -- \
    paired_columns_share_the_selection paired_masks_and_zero_weights weights::
cargo test -j 2 --locked -p yu-core --features syntax --test script_stats -- \
    complete_pairs_preserve_array_snapshots missing_columns_stay_aligned \
    binary64_compensation_centering_and_scaling paired_columns_share_the_selection --test-threads=2
```

## リストを連結するときのコピー

[カウンタの定義と注意点](2026-12-23-bioc-exchange.md#リスト連結時のコピー)を参照。
`RunInput::standard` を通したレジスタ実行で `Program.observe(65536)` の
`copied_items` を調べた。左側のリストを使い回せなかった連結について左側の長さを足した値で、
各行は別のスクリプト 1 本分。定義などを含めた最小の例でも 10 になる。
総メモリ、配列の全コピー、処理時間はこのカウンタでは分からない。
ネイティブの `float_rows` を使うファイル PCA では、[実行先の選択](../../crates/yu-core/src/effect/nominal/syntax/script/demand.rs)により
このカウンタは使われない。そちらの[リスト連結](../../crates/yu-core/src/recursive/branch/vm/lists.rs)は
左右のリストへの参照を持つ `Link` を作る。
変更後の件数を統合後の release ビルドでも照合した。

各例で `i` は 0 以上 256 未満。CSV のファイル入力は [読取りを 1 チャンクで置き換える例](../../examples/bioc/files.md#playground-で分割読み出しを試す) と同じ形を使った。
[回帰検査](../../crates/yu-core/tests/script_stats/bioc_storage.rs)では複数の関数をまとめ、
標準出力とコピーの上限を検査する。表の数値自体は固定していない。

| 内容 | 比較元 | 変更後 |
| --- | ---: | ---: |
| `factor`、整数を 10 進表記した 256 水準 | 65,290 | 10 |
| `factor`、すべて `"a"` | 32,650 | 10 |
| `group_by` 後の `summary`、256 水準 | 228,490 | 10 |
| 1 列 256 行の CSV、`fold_file_rows` | 10 | 10 |
| 同じ CSV、`fold_file_blocks 256` | 32,650 | 1,034 |
| ID と 256 数値列、`fold_feature_rows` | 131,082 | 10 |
| 引用した 256 欄を横に並べた `delimited` | 98,488 | 1,034 |
| 同じ欄を縦に並べた `delimited` | 33,208 | 1,034 |
| 引用符内の ID に `a` と LF の組を 256 回 | 163,723 | 1,291 |
| 引用符内の ID に `a` を 256 回 | 32,651 | 11 |
| `runif`、`rnorm`、`resample`、`sample_indices`、各 256 件 | 各 32,650 | 各 10 |
| `bootstrap_pairs`、長さ 256 の対から 1 標本 | 65,290 | 10 |
| `block_indices`、長さ 1 のブロックで 256 件 | 32,650 | 10 |
| `[1,3,5]` の平均を 256 回 `bootstrap` | 33,418 | 10 |
| `exact_permutation`、1 件と 63 件の 64 通り | 125,003 | 11 |
| `pca_tools`、256 特徴量で 1 成分 | 132,118 | 1,558 |
| `parallel_pca`、同じ行列で 2 回の並べ替え | 460,055 | 1,558 |
| `fit_column_scale`、転置した遅延行列 | 97,930 | 10 |
| `coverage`、1 点ずつ離れた 256 区間 | 652,303 | 778 |
| `find_overlaps`、同じ区間どうし | 97,930 | 10 |
| `reduce_ranges` と `disjoin_ranges` | 各 65,290 | 265 と 10 |
| 整数 256 個の `rle` | 97,930 | 10 |
| 整数 256 個の `rle` から `decode_runs` まで | 130,570 | 10 |
| `complete_pairs`、両列とも全件を選択 | 65,290 | 10 |
| `weighted_pvariance`、重みがすべて 1 | 65,290 | 10 |
| `weighted_pvariance`、重みが 0、1 の繰り返し | 16,266 | 10 |
| `weighted_variance`、重みがすべて 1 | 65,290 | 10 |
| `weighted_covariance_matrix`、256 行 2 列 | 130,574 | 10 |
| 同じ計算、2 行 256 列 | 131,082 | 10 |

- 群別と CSV は `850f5d178c` から `359155da1f`。数値部分を 1、ID 列は先頭とし、
  表の欄を横と縦に並べる例では各整数の 10 進表記を二重引用符で囲った。
- 乱数・再標本化は `0a6d40af48` から `cc0bc76e72`。シードは 42、値は `i` を浮動小数点数にしたもの。
  `bootstrap_pairs` と `exact_permutation` の統計量は 2 群の先頭の差。
- PCA と標準化は `0a6d40af48` から `164d0e5bac`。第 `i` 行は
  `[i+1.0,0.0,-(i+1.0)]`。平行分析の最終シードは 443356148。
- 区間は `164d0e5bac` から `407257e456`。開始位置は `2*i+1`、幅は 1。
  `rle` に渡した整数は `i`。被覆は展開せずに位置数、走数、合計だけを表示した。
- `complete_pairs` と `weighted_pvariance` は `7a82097c15` から `c1de0b0115`。
  値は `i + 1.0` で、対の右側はその符号を変えたもの。
- 分散と共分散は `f42e022ff0` から `7643b5e3b1`。`x = i+1.0` について
  `[x,2.0*x]` を行または列に持つ表を使い、重みはすべて 1 とした。

[疎行列の構築時間](2026-12-23-bioc-exchange.md#既に列順に並んだ座標の構築)は
`08a98fc686` と `0f5cc3cf6c` の比較。今回の系列ではそれぞれ `26510a7322` と
`a174c4080e` に相当する。最終版や PCA 全体の実行時間はこの数値からは求められない。

## 検査対象を特定するための対応

個別の記録のコミットは実際に検査や比較をした当時の版を指す。
今回の履歴で同じ変更を探すには右の列を使う。共通の先祖や処理系が異なるため、
右の版をビルドした時間と左の版で計測した時間を同一視しない。

| 対象 | 個別の記録 | 今回の履歴 |
| --- | --- | --- |
| 非標準化 SVD の最大値 | `0648ec3317`、`b267214e76` | `6722197bb3` |
| 近似 SVD と PCA | `dc208f519d`、`f01f504930` | `99b8aa913c` |
| 近似法の比較 | `fc9b0a93d9`、`90a77b8b54` | `c061973035` |
| 特徴量ファイルの分割 | `2087e8ec9d` | `505c1081cc` |
| ファイル入力のガイドとメソッド検査 | `9af7823dc8`、`c957086535` | `ef84a9faff`、`a949d39e1e` |
| 予測図と両向きのファイル検査 | `11d18fd0f1`、`e5106bb83b` | `f731c7315d`、`2e8a7ae549` |
| 圧縮列の組立てと選択 | `32b386b8a1`、`a4210bd98e`、`b23ebf706a` | `6c2fddc4ba`、`529ff6714b`、`76944595fa` |
| 重み付き集計と差分 | `08c2abdbd0`、`758de8ef71` | `8c8cec1f85`、`1f7533836d` |
| 欠損の核と実装 | `02f461298e`、`d95e2bdf1a` | `5df1b9720a`、`8abc15f732` |
| 分位点と検査記録 | `a3f6df9fe4`、`850f5d178c` | `5981b45008`、`6cd7a86dc0` |
| 入力中の表とファイル | `359155da1f` | `44c90fa113` |
| 乱数と標本の順序 | `0a6d40af48`、`cc0bc76e72` | `db949761c0`、`b3b465eb59` |
| PCA の特徴量と整数区間 | `164d0e5bac`、`407257e456` | `a4cca4a215`、`841f31724e` |
| 重みと共分散の列 | `f42e022ff0`、`7643b5e3b1` | `633cda800b`、`125a77814f` |
| 行列の重み付き平均 | `7a82097c15`、`5965e20934` | `3e669fb6af` |
| 補完と射影の例 | `99eb27bab2`、`1e5bb5c375` | `96629f808d` |
| 位置を共有する補題と実装 | `da2d858e96`、`c1de0b0115` | `b0b6475764`、`9752bc5583` |
| 統計のガイドと検査記録 | `177b74eac4`、`b4006e3284` | `1653d66c8a`、`30d819f6ca` |
| Playground と補完後の予測の照合 | `731f3d5852`、`3c843a569b` | `23234b00d5`、`8a3cc8a852` |
| 3 列の予測の検査記録 | `28430b4ee2` | `d14870ef05` |
| 横長のファイルの補題と分解 | `36154eb22f`、`530ca5143e` | `2403315055`、`37b0d21e50` |
| 小さい特異値の回帰と検査記録 | `d556e762d5`、`21a040941f` | `0c408ad3e7`、`0432768ea1` |
