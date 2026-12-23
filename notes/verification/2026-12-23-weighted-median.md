# 重み付き中央値と MAD の同値順（2026-12-23）

## 比較する規則

[欠損を含む表](2026-12-23-bioc-missing.md)で見つかった差を対象とする。
既定の `weighted_median` は同値を元の位置順に扱う。別の関数
`weighted_median_r` では、R 4.5.3 と matrixStats 1.6.0 の
[補間](https://github.com/cran/matrixStats/blob/1.6.0/src/weightedMedian_lowlevel_template.h)
を照合対象とする。有限な値と有限な非負の重みを使い、観測された正の重みが
少なくとも一つある場合を扱う。欠損と重み 0 の位置を除いた列を入力順に詰め、
暗黙のゼロも一つずつ数える。各位置は元の重みと対にしたまま並べ替える。
MAD の 2 回目は、元の位置順で絶対偏差を計算してから新たに並べ替える。

[R の添字付き quicksort](https://github.com/wch/r-source/blob/R-4-5-branch/src/main/qsort-body.c)
の同値順は、異なる値の位置や列の長さにも依存する。
[sort の仕様](https://stat.ethz.ch/R-manual/R-devel/library/base/html/sort.html)
から特定の同値順が将来も保たれるとは言えない。

## 核での扱い

既存のリスト、配列、整数、浮動小数点の演算で扱う。
[BiocSummaries](../../lean/Yulang/BiocSummaries.lean) の `ordered_sample` は
保持した添字の置換を仮定し、値と重みの組の多重集合と整数の総重量が保たれることを示す。
値には元の測定値と中心からの距離のいずれも使える。

補間する値を `a, b`、下側の重みの区間の中心を `lo`、上側の区間の始点を `base`、
目標位置を `target` とする。位置の単位は `center_gap` と同じく重みの 2 倍。
同じ値 `b` の先頭の重みを `u` から `v` に変えると、上側の中心は `base+u` から
`base+v` に動く。`exchange_edge` は 2 つの補間式の差に両分母を掛けると
`(target-lo)(b-a)(v-u)` になることを示す。`upper_blend` は上側の点から
補間する式との一致を正確な算術で扱う。これらはソートの実装、丸め、R や
Yulang の実行結果との対応を証明するものではない。

## 差が表れる例

欠損を除いた値は `[3,0,1,-4,0,-2]`、重みは `[1,3,4,5,6,7]`。
昇順の添字は 0 始まりで、元の位置順を保つと `[3,5,1,4,2,0]`、
R 4.5.3 の `sort.int(method="quick", index.return=TRUE)` の結果から 1 を引くと
`[3,5,4,1,2,0]` になる。下側の値 −2 に隣接する 0 の重みが 3 から 6 に
変わる。重みの 2 倍の単位で目標位置は 26、下側の中心は 17、上側の中心は
27 または 30 なので、補間した値はそれぞれ −1/5、−8/13 となる。

| 値 | 重み | 量 | 既定 | `_r` と R の参照値（概数） |
| --- | --- | --- | --- | --- |
| `[3,0,1,-4,0,-2]` | `[1,3,4,5,6,7]` | 中央値 | −0.2 | −0.6153846154 |
| `[3,0,1,-4,0,-2]` | `[1,3,4,5,6,7]` | 生の MAD | 1.4181818182 | 1.4055944056 |
| `[0,0,98]` | `[1,2,5]` | 中央値 | 56 | 56 |
| `[0,0,98]` | `[1,2,5]` | 生の MAD | 49 | 48 |

`[2,-3,-2,1,0]` に重み `[1,2,3,4,1]` を付けると、正確な中心は 0 だが、
参照先では丸めのため約 `2.22e-16` になる。絶対偏差を求めるときに ±2 が同値で
なくなるため、中心だけを 0 に戻してから R の補間を使う場合の約 1.7143 に対し、
[weightedMad](https://github.com/cran/matrixStats/blob/1.6.0/R/weightedMad.R)
の `constant=1` では約 2 になる。`_r` では重みの総和を入力順に取り、
正規化した重みを並べ替え後の順に累積して、上側の点から補間する。
MAD の 1 回目もこの順を使う。

## 実装の範囲

- [順序](../../lib/std/stats/order.yu)は添字の配列を分割する。
  比較は値だけで行い、同値をまたぐ交換を含めて R の添字順を再現する。
  分割点の割合を `(48 + phase) / 128` と表し、最初と先頭の短い区間で
  `phase` を 5 ずつ 33 を法として進める。短い区間は 11 要素以下。
  先頭以外の短い区間は挿入で整列する。短い側を先に調べ、同数なら左を先に調べる。
- [重み付き集計](../../lib/std/stats/weights.yu)は元の位置から詰めた位置への対応を
  配列に保存する。暗黙の 0 と欠損を混同しない。欠損のない軸では重みの準備を共有する。
  `_r` で並べ替える作業領域は 1 軸の長さに比例する。圧縮列の行方向の集計には
  これとは別に転置を使う。既定と反復回数の経路では従来どおり 0 の区間をまとめる。
- 有限な入力でも、重みの総和、補間する二値の差、絶対偏差が binary64 の範囲を
  超えたり、丸めで重みの区間の中心が 0.5 に届かなかったりする場合がある。
  その段階では R の順序規則を使いつつ、既存の整数単位で中心と補間を計算する。
  こうした極端な場合の R 一致、非有限値、負の重み、R の `ties` の各指定、
  属性や版をまたぐ同値順の互換性は対象外。値の有限性、重みの非負性、
  観測位置に少なくとも一つの正の重みがあることは Yulang 側で検査する。

## 数値の照合

Linux x86_64、rustc 1.100.1、Python 3.14.4、R 4.5.3、matrixStats 1.6.0、
jsonlite 2.1.0、Matrix 1.7.6、MatrixGenerics 1.22.0、DelayedArray 0.36.1、
DelayedMatrixStats 1.32.0、sparseMatrixStats 1.22.0。R と Python は照合時だけ使用した。
リポジトリのルートから、`checks` を検査用の空のディレクトリとして実行する。

```sh
export YULANG_CACHE=off
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
cargo build --locked --release -p yu-core --features syntax --bin yulang
python3 -B tools/bioc/compare_medians.py "$cli" --write-yu "$checks/medians"
python3 -B tools/bioc/compare_missing.py "$cli" --write-yu "$checks/missing"
python3 -B tools/bioc/compare_summaries.py "$cli" --write-yu "$checks/stable"
```

[同値順と数値の比較器](../../tools/bioc/compare_medians.py)では R が返す値を
有効数字 17 桁で渡し、Python の浮動小数点数として許容誤差を設けずに比較した。
この比較では正負の 0 は等しい。対象の全件で一致した。

- `−1, 0, 1` からなる長さ 1〜7 の全列、長さ 2,049 までの整列済み・逆順・
  無作為な列、小数の値と重みを含む列など 3,972 列。添字 73,350 個と、
  `weightedMedian` および `weightedMad(constant=1)` の計 7,944 個の値。
- 13×17、29×23、33×51、62×17 の表で、欠損の有無、行と列、配列・遅延・
  圧縮列の 3 形式を組み合わせた。`rowWeightedMedians`、`colWeightedMedians`、
  `rowWeightedMads`、`colWeightedMads` に対して 2,940 個の値を照合した。
  各軸には 0 と小数の重みを使い、行列の MAD は倍率 1.4826 を含めた。

[欠損の比較器](../../tools/bioc/compare_missing.py)では従来の照合を残し、
同値のある表にも連番の重みを付けた比較を加えた。MatrixGenerics の集計 480 件
（追加 48 件）、欠損位置の操作 84 件、訓練値による補完後の射影 12 件が一致した。
`_r` は圧縮列でも R の密行列と照合する。`dgCMatrix` の整数の重みに対する
反復回数の検査は別に行う。[既定の補間の検査](../../tools/bioc/compare_summaries.py)
でも 5,676 個、欠損のある表の 9,108 個、長い軸の分位点 168 個が参照値と一致した。

## 回帰と互換性の検査

最初の基点は `0ce3198da6`。この版の CLI と、ここに今回の変更を加えた版の
CLI で、上記の `stable` に保存した 13 入力、欠損を取り除いた再現例と
`[0,0,10]` の組、`examples/stats/weights.yu`、`examples/stats/covariance.yu`
の合計 16 入力を実行した。すべて終了コード 0 で標準出力と標準エラー出力の
バイト列が一致した。

```sh
python3 -B tools/bioc/check_guide.py "$cli" --write-yu "$checks/guide"
python3 -B tools/bioc/check_methods.py "$cli" --write-yu "$checks/methods"
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
python3 -B tools/stats/compare.py "$cli" --r
PYTHONPATH=tools/bioc python3 -B -c 'from check_exports import check_matrix_generics; check_matrix_generics("Rscript")'
```

- Bioc の公開関数 422 個と型・ロール 38 個の記載、実行例などの入力 58 本、
  メソッド 476 件を確認した。R の行・列関数名 76 個が Yulang の 72 名に対応する。
  公開名の照合は MatrixGenerics の部分を実行した。
- 統計ガイドの公開値 1,111 個と型・ロール 133 個、実行例 132 本、
  メソッド 806 件の検査が成功した。NumPy 2.3.5、SciPy 1.18.1 と
  R の基本パッケージを使う一般統計の比較は 5,684 件が成功した。
  `--r-packages` など他の追加オプションは使っていない。

`5d3f02c55d` までの組版・リリース関連の変更を取り込んだ。
入力の重みを配列で渡す場合は、欠損を取り除いた後に配列が書き換わっていないことも
[回帰テスト](../../crates/yu-core/tests/script_stats/bioc_missing.rs)で確認する。
[コピー数の回帰](../../crates/yu-core/tests/script_stats/bioc_storage.rs)は
長さ 256 の列に対し、リストの連結時にコピーした項目数が 8,192 未満であることを
検査する。配列の全コピー、総メモリや時間の計測ではない。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
RUST_MIN_STACK=33554432 cargo test --locked --release -p yu-core --features syntax \
    --test script_stats --test script_arrays --test script_nested_columns \
    --test script_file_chunks --test script_float_rows -- --test-threads=2
```

両方の基点で書式、依存関係、ワークスペースの型検査が成功した。指定した
5 ターゲットは順に 375、29、33、55、7 件、計 499 件が成功し、失敗・除外は 0 件。
Rust の全ターゲットのテストは実行していない。取り込み後の版でも、
数値照合の 3 本（`compare_medians.py`、`compare_missing.py`、
`compare_summaries.py`）の結果は上記と一致した。

[公理監査](../../lean/Audit.lean)に追加した 3 件は Lean 4.35.0 で
`lake build --wfail Yulang.BiocSummaries` の後に `lake env lean --trust=0` で
個別に検査した。`ordered_sample` が依存する公理は `propext` と `Quot.sound`。
`exchange_edge` と `upper_blend` には加えて `Classical.choice` がある。

`lean/` で `lake build --wfail` と `lake env lean --trust=0 Audit.lean` を実行した。
全体のビルドは最初の 40 分の実行上限に達した後、同じビルド先で再開して成功した。
公理の許可リストの検査は Yulang 147,541 宣言と SpecExamples 41 宣言で成功した。
[Lean CI](../../.github/workflows/lean.yml) にある `lake env lean --trust=0 --run` の
実行例 24 本も同じ順で成功した。取り込んだ 4 コミットに Lean の変更はない。

## 出力の比較

上記の `--write-yu` で保存した同値の検査 47 本、欠損の検査 14 本、従来の集計 13 本、
Bioc のメソッド 36 本、ガイドのうちファイルを読み出さない 51 本を使った。
さらに[同値の例](../../examples/stats/covariance.md#同値の順序を-r-の-matrixstats-に合わせる)、
[丸めと桁あふれを含むベクトル](../../crates/yu-core/tests/script_stats/weights.rs)、
[重みの配列と欠損の例](../../crates/yu-core/tests/script_stats/bioc_missing.rs)の
値を表示する手元の 3 本を加え、計 164 本を調べた。最初の基点と取り込み後の
基点で作成した今回の CLI は全件で正常終了し、標準出力・標準エラー出力が一致した。

取り込み後の版で [Playground との比較器](../../tools/stats/compare-wasm.mjs)を使い、
全 164 本で `run` と `rerun` の両方の標準出力が CLI と一致した。
下記は保存した 161 本の再検査手順。Node.js 26.14.0 と wasm-bindgen 0.2.130 を使用した。

```sh
cargo rustc --locked --release -p yu-playground --target wasm32-unknown-unknown --lib -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$checks/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg" \
    "$checks"/medians/*.yu "$checks"/missing/*.yu "$checks"/stable/*.yu \
    "$checks"/methods/*.yu "$checks"/guide/*.yu
```

また `syntax,jit` でビルドした CLI と通常版で、同じ 164 本の終了コードがすべて
0 となり、標準出力と標準エラー出力のバイト列が一致した。以下は通常版のビルド後に
保存した 161 本を比較する手順。個々のループで機械語が使われたかどうかは
確認していない。実行速度は比較していない。

```sh
cp "$cli" "$checks/native"
cargo build --locked --release -p yu-core --features syntax,jit --bin yulang
python3 - "$checks/native" "$cli" "$checks"/medians/*.yu "$checks"/missing/*.yu \
    "$checks"/stable/*.yu "$checks"/methods/*.yu "$checks"/guide/*.yu <<'PY'
from pathlib import Path
import subprocess
import sys

def outputs(binary, source):
    r = subprocess.run([binary, "run"], input=source, capture_output=True, check=True)
    return r.stdout, r.stderr

for path in sys.argv[3:]:
    source = Path(path).read_bytes()
    assert outputs(sys.argv[1], source) == outputs(sys.argv[2], source), path
PY
```

## 補間を切ったときの 4 通りの境界処理

基点は `cfdd4ff418`。[境界の指定](../../examples/stats/covariance.md#補間せずに境界の選び方を指定する)
は既存の関数適用と構造体で表す。`weighted_median_with` は正の重みのある観測値を
`weighted_median_r` と同じ順に並べ、正規化した重みの累積が初めて 0.5 を超えたところで止まる。
直前の累積値を 1 から引いて 0.5 を超えないときだけ、二つの値と左右の質量を
`median_cut` として受け取る関数を実行する。補間や MAD の既存の呼び出し方は変えていない。

[matrixStats 1.6.0 の実装](https://github.com/cran/matrixStats/blob/1.6.0/src/weightedMedian_lowlevel_template.h)
に合わせた判定では、値 `[-1,1]`、重み `[0.49999999999999994,0.5]` のとき、
重みの和が 1 に、右の質量が 0.5 に丸められる。`tie_mean` は 0、
`tie_weighted` は 2 の −54 乗を返す。重みの総和が溢れた場合は、
マスクを通過した位置だけで整数の累積を取り直す。平均の和が溢れる場合は各項を先に半分にする。
この二つの極端な場合の一致は R 側に求めず、個別に回帰検査した。

[BiocSummaries](../../lean/Yulang/BiocSummaries.lean) の `median_cut` は
境界前後の質量の不等式と等分の条件を自然数で扱う。`tied_average` は質量が等しいときの
二つの平均の関係を分母を払った形で示す。`lake build --wfail Yulang.BiocMissing` と
`lake env lean --trust=0 --stdin` で両方を調べ、公理は `propext`、`Classical.choice`、
`Quot.sound`。浮動小数点の丸めやソースとの対応はこの主張に含まれない。

Linux x86_64、R 4.5.3、matrixStats 1.6.0、jsonlite 2.1.0、`YULANG_CACHE=off`。
上の [compare_medians.py](../../tools/bioc/compare_medians.py) を拡張して実行した。
3,978 列で添字 73,367 個、補間・生の MAD・4 種の境界処理を合わせて 23,868 個、
行列の同じ 4 形状で行・列、3 表現、欠損の有無を含めて 8,820 個の数値が一致した。
比較には有効数字 17 桁を使い、数値の許容誤差は設けていない。正負の 0 は等しい。
追加の [列の検査](../../crates/yu-core/tests/script_stats/weights.rs)では独自の関数、
候補が一つのときの非実行、[行列の検査](../../crates/yu-core/tests/script_stats/bioc_missing.rs)
では欠損を読み出すと停止する入力と、呼び出し元の重み配列の保持も確認した。
