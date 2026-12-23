# 疎行列・ファイル・PCAtools の統合検査

基点は `b0f1736ce2`。標準ライブラリと処理系の組合せは `2087e8ec9d`。
以降の `9af7823dc8`、`c957086535`、`11d18fd0f1`、`e5106bb83b` はガイド・検査・作図例。
[主成分分析の入口](../../examples/bioc/README.md#主成分分析の入口を選ぶ)に入力と向きの一覧がある。
比較に使用した R や Python は Yulang での実行には不要。

## ビルドと回帰

Linux x86_64、rustc 1.100.1。リポジトリのルートから次を実行した。

```sh
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
cargo build --locked --release -p yu-core --features syntax,pdf --bin yulang --lib --example math_pdf
cargo test -j 2 --locked --release -p yu-core --features syntax,pdf \
    --test script_stats --test script_arrays --test script_nested_columns \
    --test script_file_chunks --test script_float_rows -- --test-threads=3
```

書式、依存関係、ワークスペースの型検査、release ビルドが成功した。
上記の 5 ターゲットは順に 309、29、30、47、7 件、計 422 件が成功。除外・失敗は 0。
`script_file_chunks` のうち 17 件が [Bioc の入出力](../../crates/yu-core/tests/script_file_chunks/bioc_files.rs)。
Rust 全ターゲットのテストは実行していない。

## ライブラリとの照合

R 4.5.3 と各スクリプトが使うパッケージ、Python 3.14.4、NumPy 2.3.5、
pandas 3.0.6、SciPy 1.18.1、scikit-learn 1.10.0、pypdf 6.9.2 を使用した。
以下の `checks` は検査ごとに入力を残す空の作業ディレクトリ。

```sh
out=${CARGO_TARGET_DIR:-target}
cli="$out/release/yulang"
checks=$(mktemp -d)
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
for tool in check_guide check_methods compare compare_sources compare_sparse compare_randomized; do
    python3 -B "tools/bioc/$tool.py" "$cli" --write-yu "$checks/$tool"
done
python3 -B tools/bioc/compare_files.py "$cli" --shapes
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
python3 -B tools/stats/compare.py "$cli" --r --sklearn
python3 -B tools/stats/check_figures.py "$cli" --math-pdf "$out/release/examples/math_pdf"
```

| 検査 | この版での確認内容 |
| --- | --- |
| [ガイド](../../tools/bioc/check_guide.py) | 20 モジュールの公開関数 258 個、型と role 32 個の記載を確認。41 例が成功 |
| [メソッド](../../tools/bioc/check_methods.py) | 184 名、同名の複数の定義を含む 284 件が関数または例の値と一致。うち 96 件は通常・遅延・疎行列の集計 |
| [PCAtools と注釈](../../tools/bioc/compare.py) | PCAtools 2.22.4 の 19 例を密・疎・特徴量ファイルの各入力で照合。成分選択、負荷量、別の地点への射影、注釈の並べ替え、複数の測定の対応、密と遅延各 30 集計、区間 9 例と連長圧縮も照合 |
| [分解](../../tools/bioc/compare_sources.py) | BiocSingular 1.26.1、DelayedArray 0.36.1、ScaledMatrix 1.18.0。SVD 23 例でベクトルの有無、PCA 21 例で別の観測への予測を照合 |
| [圧縮列](../../tools/bioc/compare_sparse.py) | Matrix 1.7.6、sparseMatrixStats 1.22.0、SparseArray 1.10.10。構築、選択、積、結合、30 集計、Matrix Market の入出力を照合 |
| [近似法](../../tools/bioc/compare_randomized.py) | NumPy で同じ乱数列から独立に計算した 15 例と照合。重複する特異値では部分空間で比較 |
| [ファイル](../../tools/bioc/compare_files.py) | [両向きの検査](2026-12-23-streaming-bioc.md#同じ入力を縦横両方で照合する)は 137 例が成功。観測と特徴量が行の表を各 60 例、一時ファイルに移る縦長・横長の 2 例、近似法 15 例 |
| 統計全体 | 76 モジュールの公開値 1,105 個、型と role 133 個、130 例。800 メソッドの関数との一致、`--r --sklearn` の 6,212 件の照合が成功。他の任意スイートは含まない |

メソッドの検査ではモジュール名とメソッド名ごとに、具体的な定義数と実行した例数を照合する。
公開関数自体がメソッドを呼び出す場合もあるため、この検査は呼び出し方による差を調べるもの。
計算結果の独立な参照値には上表の R、NumPy などを使った。
[新しい地点の例](../../examples/yumark_statistics/pcatools_files.yu)を含む
[作図の検査](../../tools/stats/check_figures.py)では、統計図 25 種と PCAtools 7 種の寸法と描画命令、
原稿 5 本から出力した PDF 6 ページと HTML 内の SVG 17 図を検査した。
新しい例の 2 枚の散布図では、全 12 点の中心を SVG のパスから計算した。
第 1 成分の得点は `(5 × offset + level − 10) / √26`、第 2・第 3 成分は `drift` と `change`。
この式を描画座標に変換した値との絶対差は各軸で 1e-7 未満だった。

## Playground と CLI

Node.js 26.14.0、wasm-bindgen 0.2.130。[比較器](../../tools/stats/compare-wasm.mjs)
で Wasm の `Playground.run`、`rerun` と CLI の標準出力を比較した。
前節の `out`、`checks`、`cli` を引き継ぐ。

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$checks/pkg" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg" "$checks"/*/*.yu
node tools/stats/compare-wasm.mjs "$cli" "$checks/pkg"
```

上のコマンドで生成した入力はガイド 36、メソッド 22、`compare` 53、`compare_sources` 23、
`compare_sparse` 2、`compare_randomized` 15 の計 151 本。
ガイドの [`read_chunk` に応答する例](../../examples/bioc/files.md#playground-で分割読み出しを試す)
は追加時に単独で検査し、入力集合が更新前の 35 本とこの例の和であることも確認した。
ほかに [1 万列の見出し](2026-12-23-streaming-bioc.md#幅の大きな表の名前検査)、
[大きい値を中心化する 2 例](../../crates/yu-core/tests/script_stats/bioc_products.rs)
の数値を `say` で出す入力 3 本、および [一般統計](../../examples/stats/README.md)の
外部ファイルに依存しない 55 例を検査した。以上 209 本で出力が一致した。
ブラウザの UI は操作していない。ネイティブのパス・数値行の一時ファイルや
PDF・HTML 出力は CLI 側で検査した。

## Lean の範囲

`lean/` で `LEAN_NUM_THREADS=3` とし、`lake build --wfail`、
`lake env lean --trust=0 Audit.lean` と
[Lean CI](../../.github/workflows/lean.yml)にある `lake env lean --trust=0 --run` の
24 例が成功した。ビルドは最初の 1,800 秒で 2,689 項目まで進み、同じビルド先で
残りを完了した（全 2,697 項目）。

[Audit.lean](../../lean/Audit.lean)に追加した [BiocSparse](../../lean/Yulang/BiocSparse.lean)
13 件と [BiocFiles](../../lean/Yulang/BiocFiles.lean) 17 件の各名前を監査出力と照合した。
6 件は `propext, Quot.sound`、24 件は `propext, Classical.choice, Quot.sound` に依存した。
[疎行列と射影](2026-12-23-sparse-decompositions.md)および
[ファイルと分割](2026-12-23-streaming-bioc.md)の各節に前提を記した。
これは有限和、与えられた行列間の関係、添字対応などについての結果である。
Yulang ソースから実行系への変換、ホストや binary64 の丸め、近似の精度保証は含まない。

## 測定した版と検査した版

[処理段階別の記録](2026-12-23-bioc-phases.md)にある `0648ec3317` の変更は
`b267214e76`、[通常法と近似法の比較](2026-12-23-sparse-decompositions.md#少数の成分を求めるときの時間)
にある `dc208f519d` の変更は `f01f504930` に対応する。
計測器を含む `fc9b0a93d9` の変更は `90a77b8b54` に対応する。
`3efd1c5051..d039f7569d` と、処理系の更新後の `b0f1736ce2..b5497f8fa4` の
`git diff --binary` が同一であることを確認した。
ここに記した機能検査には更新後の処理系を使った。更新後の性能は再計測していない。
