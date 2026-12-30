# 小数メソッドの精度、実行経路と処理時間

[設計と利用者の選択](../../design/2026-12-30-float-methods.md) に従い、12 個のメソッドと
`float::pi` を追加した。角度はラジアン。`round` は偶数丸めで、`floor`、`ceil` ともに
小数を返す。処理系は `libm` 0.2.16 のソフトウェア実装に固定し、演算が返す NaN の
ビット表現も正規化する。負の平方根は共通メソッドでは NaN になる。
`std::stats::numeric` は従来の負数の診断、ゼロ、無限大、オーバーフローとアンダーフローの
分岐を先に扱う。作図や物理など既存の呼び出し元の入口を保った。

## 比較結果

[入力生成](inputs.py) は符号付きゼロ、非正規化数、半整数、端点、無限大、NaN を含む。
[通常の表示](decimal.txt) と [結果の 64 ビット](hex.txt) でそれぞれ **1,215 値** が一致した。
`hex.py` では検査用の別のソースツリーで、最終表示だけを 16 桁の 16 進数に変更した。
ゼロの符号と NaN の全ビットを比較した。記録のハッシュは各群の全行（改行込み）に対する値。

- 全 5 群で CLI 通常版、JIT 機能付き CLI、`--print-roots` による Script、
  Wasm の Playground の `run` と `rerun` を照合した。Wasm のホストは Node。
- メソッドと定数の 1,015 値では [独立した検査](diff.rs) でレジスタへのコンパイルを必須とし、
  通常・観測付き実行と Script の出力を照合した。残りの 200 値は統計の関数を通す。
  CLI には経路の自動選択があり、JIT 有効時にも個々の演算が機械語化されるとは限らない。
- R 4.5.2 と [照合](scalar-values.csv) した。メソッドと定数で両者とも有限な 815 組は、
  二つのゼロを同じ位置と数えて隣接する binary64 値の 1 区間以内。統計では新旧とも
  `expm1` が最大 2 区間、他は 1 区間以内。R は比較対象であり、正しい丸めの証明ではない。
- [R と異なる特殊値](pow-differences.txt) は `pow` の非有限値を含む 14 組と
  ゼロの符号 1 組。利用者の選択で同梱実装に合わせた。[3 例](special.yu) の順に
  `8000000000000000`、`3ff0000000000000`、`7ff0000000000000` となる。
- テストの期待値を変更する前に [Procrustes 解析の 14 値](procrustes.csv) を調べた。
  旧版は 14 値すべてが R と一致し、新版では 13 値が変わった。最大絶対差はスケールの
  **4.440892098500626 × 10⁻¹⁶**。該当する 2 テストだけで量ごとに許容誤差を設定した。
  配列の形と元からゼロになる誤差の検査を保った。

`984334c90d` に変更を載せた版で `script_stats` 658 件を通した
（release のライブラリと最適化レベル 1 のテスト本体）。ライブラリの対象部分と
CLI、レジスタ、行推論、物理、リスト、キャストなどの回帰を通常・JIT の該当構成で
延べ 5,559 件実行、失敗 0、無視 14。`lean/Fresh/check.sh` の監査は 57,754 宣言。
新規の `arity`、`dispatch`、`accepts` の依存公理は `propext`。
[核](../../../lean/Fresh/FloatMethods.lean) は解決済みの呼び出し、個数、型と引数順を扱う。
超越関数の近似と Rust への実装対応は定理の範囲外。

## 統計側からの計測

[計画](plan.md) と外部の 2026-12-30 v2 を用いた。`eb4bbcdc25` 上でこの変更の
実行部分だけを比較。i7-12700 の論理 CPU 8 に固定。キャッシュ無効、release。
入力作成と起動は計時外。他ビルドの負荷あり。6 周で実行順を交互に入れ替え、
各プロセスの最初の試行を捨て、残りの中央値を取り、その 6 値の中央値を示す。
`glmparts` は各関数 2 試行中 1 試行、残りは 8 試行中 7 試行が対象。
[生値](paired.csv) と [範囲と結果](paired.txt) を参照。単位は ms。

| 処理 | 変更前 | 通常 | JIT 有効 | R | Python ライブラリ |
| --- | ---: | ---: | ---: | ---: | ---: |
| exponential 4,000 回 | 22.381 | 4.592 | 4.527 | — | — |
| log1p 4,000 回 | 23.118 | 7.241 | 7.326 | — | — |
| root 4,000 回 | 19.800 | 5.108 | 5.692 | — | — |
| sigmoid 4,000 回 | 24.637 | 5.598 | 5.889 | — | — |
| 正規分布の裾 2,000 回 | 255.394 | 99.959 | 97.448 | 0.137 | SciPy 0.036 |
| 正規乱数 20,000 個 | 286.915 | 105.674 | 108.422 | 1.099 | NumPy 0.213 |

`exponential` 1 回当たりで 5.595 → 1.148 µs。合計のループと結果の出力を含む。
他言語の配列演算との間には大きな差が残る。乱数は集計にゼロを掛けた出力で、
乱数列の一致や分布の検査には使えない。ここから一般化線形モデル全体の比は推定しない。

## 再現

リポジトリのルートから実行する。`wasm32-unknown-unknown`、`wasm-bindgen-cli` 0.2.130、
Node、R を用意する。時間の再現には外部入力 `v2/{sc,st}` と NumPy 2.6.0、
SciPy 1.18.1 が要る。数値の照合用にはこのディレクトリで入力を生成できる。

```bash
set -euo pipefail
ulimit -s 65536
e=$PWD/notes/verification/2026-12-30-float-methods
d=$(mktemp -d)
bash "$e/versions.sh" "$d/versions"
cp -a "$d/versions/after" "$d/versions/hex"
python3 -B "$e/hex.py" "$d/versions/hex"
python3 -B "$e/inputs.py" "$d/floats"
for tag in up after hex; do
    src="$d/versions/$tag"
    CARGO_TARGET_DIR="$d/$tag" cargo build --release --locked \
        --manifest-path "$src/Cargo.toml" -p yu-core --features syntax,pdf --bin yuami --lib
    if [[ $tag == up ]]; then continue; fi
    CARGO_TARGET_DIR="$d/$tag-jit" cargo build --release --locked \
        --manifest-path "$src/Cargo.toml" -p yu-core --features syntax,pdf,jit --bin yuami --lib
    CARGO_TARGET_DIR="$d/$tag-wasm" cargo rustc --release --locked \
        --manifest-path "$src/Cargo.toml" -p yu-playground --target wasm32-unknown-unknown \
        --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target nodejs --out-dir "$d/$tag-js" \
        "$d/$tag-wasm/wasm32-unknown-unknown/release/yu_playground.wasm"
    bash notes/verification/2026-12-29-word-counts/link.sh \
        "$e/diff.rs" "$d/$tag/release" "$d/$tag-check"
    mode=decimal
    if [[ $tag == hex ]]; then mode=hex; fi
    python3 -B "$e/compare.py" "$mode" "$d/floats" "$d/$tag/release/yuami" \
        "$d/$tag-jit/release/yuami" "$d/$tag-check" "$d/$tag-js/yu_playground.js" >"$d/$mode.txt"
    diff -u "$e/$mode.txt" "$d/$mode.txt"
done
before="$d/up/release/yuami"
plain="$d/after/release/yuami"
jit="$d/after-jit/release/yuami"
python3 -B "$e/values.py" "$d/floats" "$before" "$plain"
python3 -B "$e/procrustes.py" "$before" "$plain"
taskset -c 8 python3 -B "$e/cost.py" "$V2" 6 "$before" "$plain" "$jit" \
    "$(command -v python3)" >"$d/paired.csv"
python3 -B "$e/cost.py" "$d/paired.csv"
```
