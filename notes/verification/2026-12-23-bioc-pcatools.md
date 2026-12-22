# 注釈付きの配列、PCAtools、入れ子の列の検査

2026-12-23。対象は [`std::bioc` の使用例](../../examples/bioc/README.md)と
[PCAtools の手引き](../../examples/bioc/pcatools.md)。初回の照合は `e5a500eccd` を基にした。
公開用に `3fdaf99817` に載せ直した後のコミットを以下に記す。
`0ad92bdf10`、`5990f1266c`、`31ddee2cdc`、`dc4a2fefda` で入れ子の列を扱い、
`54cd40b112` で標準ライブラリと照合用プログラムを追加した。
検査用の入力は人工データ。実行に R は不要で、比較時だけ公開パッケージを使う。

## 格納と実行

- 測定値は [`array (array (array float))`](../../lib/std/bioc.yu) に格納する。
  `assay_array_at` は指定した測定行列を配列として取り出す。
  `assay_at` は各行を `list float` として扱えるように、外側を `array (list float)` に組み直す。
  [§4b](../../spec/04b-arrays.md) の要素型の不変性と既存の統計関数の入力型を保った。
  主成分の回転は 1 本の `array float` を更新する。得点・負荷量は各行を実体化し、
  `array (list float)` として公開する。注釈表や可変長の集計途中ではリストも使う。
- [列の生成](../../crates/yu-core/src/effect/nominal/syntax/script/lists/columns.rs)では、
  入れ子ごとに親の長さの列を記録する。親の範囲をその子の位置と個数に読み替え、積の各フィールドを別々にたどる。
  [VM](../../crates/yu-core/src/recursive/branch/vm/lists/walk.rs) は前進時に同じ長さ列を先頭から数え直さない。
  読み出し先と深さごとに進行位置を持ち、参照元の変更や後退時は再計算する。
  `&xs[i]` で行全体を更新するときは、古い境界を全て読んでから長さと値を差し替える。
- `[]` を起点にした `fold` では、型の制約から分かった列をループ前に用意する。
  構造を持つ列を汎用関数に渡す場合、要素の構造が適用まで定まらないことがある。
  その場合に備えて未固定の空の初期値では先頭 1 件用と残りのループ用の処理を生成する。
  この経路にはコールバック本体を 2 か所で変換するコストがある。
  実行は空なら 0 回、要素があれば各 1 回で、後続部分のコピーは作らない。
  型注釈などで固定した要素に別の列を当て直さない。
- [入れ子の回帰例](../../crates/yu-core/tests/script_nested_columns.rs)は空行、タプルの各列、
  構造体のフィールド、連結、両端からの分割、範囲外、別名を残した更新、部分適用、コールバックの副作用を含む。
  別に Python の `Random(674391)` で深さ 3〜6 の不ぞろいな値を 80 組作り、`list` と `array` を交互に使った。
  3 回の行差し替え、更新前の値、展開による連結、先頭と末尾を抜いた部分、添字 `[0,1,0]` の順での読み出しを照合した。
- 開発中、既定スタックのデバッグテストで `median` を含む例と設定ファイルのパースがスタック不足になった。
  整数・浮動小数の安定ソートは比較をその場で行い、コンパイラは添字の評価や初期値の準備に使う
  一時領域を通常の呼び出しに持ち越さないようにした。切り分けで `cli_cps` を一度 32 MiB でも検査した。
  修正後の回帰検査では `RUST_MIN_STACK` を指定していない。

## 核で検査した範囲

- [NestedColumns](../../lean/Yulang/NestedColumns.lean) は任意のリストを前・中・後に分けたときの
  長さの和と平坦化後の範囲、2 段の読み替え、置き換え、行追加の畳み込みを扱う。
  `specializeFirst` は任意のモナドで先頭を 1 回扱う場合と `List.foldlM` が同じ計算になることを表す。
- [BiocAlignment](../../lean/Yulang/BiocAlignment.lean) は指定した添字列に対する形状、注釈、
  行と列で向きの異なるサンプル座標の対応、多対一の選択、ブロックごとの畳み込みを扱う。
  寄与率では分母を与えた上で先頭成分だけを取る操作、平行分析では採択の連続する先頭部分を扱う。
- [BiocIntervals](../../lean/Yulang/BiocIntervals.lean) は整数区間の重なりと幅 0 の境界、
  重み付きの開始・終了イベントを足した被覆、連長を併合したときの復号を扱う。
- `lean/` で `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と
  [Lean CI](../../.github/workflows/lean.yml) の `--run` 24 本を実行した。
  新規 28 補題の依存は `propext`、`Classical.choice`、`Quot.sound` の範囲。
  Rust の全経路とソースからの対応、ヤコビ法の収束や浮動小数点誤差の証明は含まない。

## R との数値照合

[参照値を作る R プログラム](../../tools/bioc/reference.R)を
[比較プログラム](../../tools/bioc/compare.py)から呼ぶ。R 4.5.2、jsonlite 2.0.0、
Python 3.14.4。数値は `math.isclose` の相対許容差 2×10⁻¹⁰、絶対許容差 2×10⁻¹²。
形状、真偽値、両方が整数のときの値は完全一致で調べる。

| 照合に使ったパッケージ | 検査した内容 |
| --- | --- |
| [PCAtools](https://bioconductor.org/packages/release/bioc/html/PCAtools.html) 2.26.0、BiocSingular 1.22.0 | 主成分分析 19 例。縦長、横長、正方形、転置、中心化、標準化、低分散行の除外、成分数指定、多重・ゼロ特異値 |
| PCAtools、RMTstat 0.3.2 | 5 種の寄与率曲線、縦横比の異なる 2 行列での Marchenko–Pastur と Gavish–Donoho のしきい値・個数。雑音分散は指定 |
| PCAtools、R の `cor.test` と `p.adjust` | 注釈との Pearson 相関、p 値、BH 補正。欠測を含む列と定数列について有効件数・マスクも確認 |
| SummarizedExperiment 1.36.0、SingleCellExperiment 1.28.1 | 2 枚の測定行列、注釈、サンプルが行に並ぶ低次元座標の選択 |
| MultiAssayExperiment 1.32.0 | 欠けた観測や反復測定を含む対象の選択、共通部分と反復測定の集約 |
| MatrixGenerics 1.18.1、matrixStats 1.5.0、DelayedArray 0.32.0 | 行・列の 30 集計、列の反復を含む取り出し、転置、変換、端数の出るブロック |
| IRanges 2.40.1、S4Vectors 0.44.0 | 空入力、幅 0、負の座標を含む 9 組。重なり、集合演算、分割、整数重み付き被覆、連長圧縮と窓の取り出し |

単独の主成分は得点と負荷量の符号を一緒にそろえる。重複した非零特異値では部分空間への射影と
復元への寄与を比較する。零特異値では得点がほぼ 0 であることを調べ、基底の向きは固定しない。
全例で負荷量の直交性、特徴量の並びを逆にした再射影、元の単位での復元も調べた。

平行分析は乱数列の差を分離した。`PCAtools::parallelPCA` の 7 反復の表を選択関数に渡す検査と、
Yulang の種 33 に合わせた並べ替えを R で作り、毎回の `PCAtools::pca` の寄与率と比べる検査を行った。
後者は 2 成分の 5 反復と、低分散行を除いて標準化する 3 反復。R と Yulang で種だけそろえたときの
乱数列の一致は仮定していない。

```sh
cargo build --release --locked -p yu-core --features syntax,pdf --bin yulang --example math_pdf
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
python3 tools/bioc/compare.py "$cli" --write-yu "$out/bioc-ref"
python3 tools/bioc/check_guide.py "$cli" --write-yu "$out/bioc-guide"
python3 tools/stats/check_guide.py "$cli"
python3 tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
```

## 回帰と再現手順

- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` が通った。
  デバッグビルドでは下記の 39 件、321 件、847 件、336 件が全て通った。
  リリースビルドでは統計 252 件（うち [Bioconductor 関連](../../crates/yu-core/tests/script_stats/bioc.rs)
  14 件）と入れ子 11 件が通った。入れ子の 11 件は両ビルドで実行した。
- `b4d472effb` のソートでは、同順位を含む小数と逆順の `2^53+1`、`2^53` を同じプログラムで扱う。
  別途 Python の `Random(774911)` で要素数 0〜66 と 95〜97、127〜129、255〜257 の 76 通りに対し、
  −8〜8 の整数の 1/8 倍の安定順位と、同じ範囲の整数に 2⁵³ を加えて始点とした
  幅 1 の区間の併合結果を照合した。後者は整数の集合を昇順に並べて隣接するものをまとめた。
- [手引きの検査](../../tools/bioc/check_guide.py)は 9 モジュールのトップレベルの公開関数 144 個を一緒に開き、
  型・ロール 14 個を含む名前の掲載、手引きの 9 断片、計算例 5 本、描画の値を確認した。
  既存の統計用の手引きでも 76 モジュールの公開値 1,105 個、型・ロール 133 個、例 130 本を検査した。
- [作図の検査](../../tools/stats/check_figures.py)は従来 25 個と追加 7 個のメソッドについて、
  関数を呼んだときと紙面寸法と描画命令全体が一致することを調べた。
  `pypdf` 6.9.2 で 4 原稿のページ数と見出し・図番号を読み、HTML では SVG 内の座標とラベルも検査した。
  [PCA の例](../../examples/yumark_statistics/pcatools.yu)は A4 2 ページ、図 5 点。
  `pdftoppm` で両ページを確認し、[第 1 ページ](../../examples/yumark_statistics/pcatools-1.png)と
  [第 2 ページ](../../examples/yumark_statistics/pcatools-2.png)の見本を再生成して一致を確認した。

```sh
cargo test --locked -p yu-core --features syntax --lib -- \
  ::lists:: bundled_mark_trees_match_standard_parse --test-threads=3
cargo test --locked -p yu-core --features syntax \
  --test script_file_chunks --test union_index --test script_arrays \
  --test script_choice --test script_list_ports --test script_list_view \
  --test script_lists --test script_patterns --test script_text \
  --test script_reference_annotations --test script_float_rows \
  --test script_nested_columns --test script_handler_state --test script_handlers \
  --no-fail-fast -- --test-threads=3
cargo test --locked -p yu-core --features syntax --test script_rows -- --test-threads=3
cargo test --locked -p yu-core --features syntax \
  --test script_resumed_hygiene --test cps_runtime --test cli_cps --no-fail-fast -- --test-threads=3
cargo test --locked --release -p yu-core --features syntax,pdf \
  --test script_stats --test script_nested_columns --no-fail-fast -- --test-threads=3
```

## CLI と Playground

- 比較側から書き出した 32 本と手引き側から書き出した 16 本を別々のファイルに保存した。
  それぞれ個別の `XDG_CACHE_HOME` を使い、`YULANG_CACHE=off`、通常の初回、通常の再実行で
  終了コードと標準出力・標準エラー出力が一致した。45 本では初回に作られた `.yuc` の更新時刻を固定し、
  再実行後も時刻が変わらなかった。残る 3 本では保存ファイルは作られなかった。
- Node.js 26.14.0、wasm-bindgen 0.2.130 で [Playground と比較](../../tools/stats/compare-wasm.mjs)。
  この 48 本と、外部ファイルを必要としない既存の統計例 55 本について、`run` と `rerun` がともに
  ネイティブ CLI と同じ標準出力になった。Wasm で比較したのは描画データまでで、PDF と HTML の書き出しは CLI で確認した。

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
  -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/stats-web" \
  "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web" "$out"/bioc-guide/*.yu "$out"/bioc-ref/*.yu
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web"
```

## 作業配列の比較

ヤコビ回転で同じ位置の読み書きを繰り返すので、連結した列を回転の前に 1 回だけ実体化する案を比較した。
1 掃引で `p(p−1)/2` 組の列を調べる。1 組の内積は長さ `n`、回転するときの更新は長さ `n+p`。
`array` 版は準備時に `p(n+p)` 要素の平坦化を要求する。掃引回数や収束条件は変えない。

- Linux x86_64 (WSL2)、Rust 1.100.1。`892fbbc98f` の
  `cargo build --locked --release -p yu-core --features syntax --bin yulang`。
  その時点の比較用関数をファイルに含め、CLI の起動、検査、実行、出力の受け取りを計時した。
  別途 Lean のビルドも進んでいた。CPU を専有していない。
- `rnorm 312 4096` の 256 行 × 16 列。`list float` の連結結果を渡す場合と、
  `[..flat]` で `array float` にして渡す場合。回転後の列、列の平方和、順位の出力は全 8 回とも
  256,327 バイトで一致した。
- 各 1 回の予熱後、先に実行する側を入れ替えて 3 組。外部プロセス 8 回、計時区間の合計約 7.48 秒。

| 作業領域 | 予熱 (秒) | 3 回の中央値 (秒) | 最小–最大 (秒) |
| --- | ---: | ---: | ---: |
| `list float` | 1.052 | 0.957 | 0.911–0.989 |
| `array float` | 1.012 | 0.841 | 0.838–0.884 |

この入力では中央値が約 12% 短かったため、回転の作業領域を配列にした。
平行分析向けに後から追加した固有値だけを求める分岐、検査済みプログラムの再利用、最終版全体は計時していない。
別の形状、全統計関数、Wasm に対する速度の主張はしない。

<details>
<summary>計時時点と同じ 2 本の入力を生成する手順</summary>

実装 `54cd40b112` の `lib/std/stats/multivariate.yu` から、回転行列を常に求める計時時点の形に戻す。
生成部分の 2 本を計時時のファイルとバイト単位で照合した。以下を `compare.py` に保存し、
その版のルートから `python3 compare.py /path/to/892fbbc98f/release/yulang` とする。

```python
from pathlib import Path
import statistics, subprocess, sys, tempfile, time
s = Path("lib/std/stats/multivariate.yu").read_text()
f = s[s.index("my jacobi(vectors:"):s.index("// Lloyd")]
f = f.replace("my jacobi(vectors: bool, ", "our jacobi_columns(")
f = f.replace("    my stride = if vectors: n+p else: n\n", "")
f = f.replace("        if not vectors: a+col\n        else:\n            my eye",
              "        my eye").replace("            a+col+eye", "        a+col+eye")
f = f.replace("j*stride\n        my add", "j*(n+p)\n        my add")
f = f.replace("orthogonalize n p stride", "orthogonalize n p")
f = f.replace("stride: int, flat: array float) =", "flat: array float) =\n    my stride = n+p")
a = """use std::stats::*
use std::stats::numeric::*
use std::stats::sample::*
""" + f + r"""
my x = rnorm 312 4096
my v i = (0..<256).fold []: \a j -> a + [x.values[256*i+j]]
my cols:list (list float) = []
my matrix = (0..<16).fold cols: \xs i -> xs+[v i]
my fit = jacobi_columns matrix
say fit.squares
say fit.indices
say fit.rotated
"""
b = a.replace("p: int, flat: array float", "p: int, flat: list float")
b = b.replace("orthogonalize n p [..flat]", "orthogonalize n p flat")

with tempfile.TemporaryDirectory() as directory:
    inputs = [Path(directory, f"measure{k}.yu") for k in (0, 1)]
    for name, src in zip(inputs, (b, a)):
        name.write_text(src)
    times = [[], []]
    reference = None
    for pair in range(4):
        for k in ((0, 1) if pair % 2 == 0 else (1, 0)):
            start = time.perf_counter()
            result = subprocess.check_output([sys.argv[1], inputs[k]], timeout=65)
            duration = time.perf_counter() - start
            if reference is None:
                reference = result
            assert result == reference
            print(pair, k, duration)
            if pair:
                times[k].append(duration)
    print(len(reference))
    for sample in times:
        print(min(sample), statistics.median(sample), max(sample))
```

</details>

## 今回の範囲外

- 有限の密行列が対象。遅延読み出しでは必要な部分だけを計算できるが、主成分分析自体は行列をメモリに置く。
  大規模な実データ、疎行列・ファイル形式の変換、R の S4 オブジェクトや ggplot2 のレイヤーとの互換性は検査していない。
  軸の向きや注釈の扱いは [PCAtools 形式の手引き](../../examples/bioc/pcatools.md)を参照。
- ここで扱った更新は選択した行全体の置き換え。連続した添字への代入や入れ子全体の等値比較は追加していない。
  整数範囲の `fold` で名前付き構造体を集める場合など、`[]` だけでは列を決められないことがある。
  この場合は `my initial: list obs = []` のように初期値に注釈を付ける。
  後続の文で初めて行の型が決まる可変変数にも、宣言時に型を指定する。
