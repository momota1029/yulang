# 配列に含まれる小数のメソッドと集約

[計画](plan.md) に従い、[小数メソッド](../2026-12-30-float-methods/README.md) を使う
`map` と `fold` の呼び出しを調べた。`c16cc72c7f` 上でこの実行部分だけを比較した。
[比較版の準備](versions.sh) で `b5088ec930` の変更を取り出せる。

## 変更範囲

厳格な引数を持つ関数を列の計算に展開できる場合に、メソッドの種類と引数順を記録する。
通常版の列単位の計算と JIT では、単一要素の実行と同じ同梱関数を呼ぶ。
引数の個数と型は既存の入口で検査する。整数を混ぜたときは列の変換検査も通す。
機械語内の呼び先はコンパイラが選ぶ固定アドレスであり、入力の値は引数にだけ使う。
単項も二項も C の呼出規約で引数を小数 2 個とし、単項は 2 個目を無視する。

通常の数値ループで先頭要素も処理できなかった場合、まだ列での実行を試していなければ
1 回だけ試す。先に消費した部分がある場合には繰り返さない。引数の評価を保てない場合や
演算を展開できない場合は元の経路に任せる。新しいプリミティブの追加や
超越関数の近似式の変更はない。核の適用範囲は
[FloatMethods](../../../lean/Fresh/FloatMethods.lean) と同じであり、
JIT のコード生成や Rust 実装との対応を証明したものではない。

## 実測

各処理は `i = 1..32768` について事前に用意した `x = i / 8192` を変換して総和を取る。
i7-12700 の論理 CPU 8 に固定、release、キャッシュ無効。他のビルドと並行した。
[測定プログラム](loops.py) で各処理を 3 回予熱して 9 回計測した。各プロセスの中央値を
8 周集め、下表にその中央値を ms で示す。最初は参照値のため Rust から始め、
それ以外の順序は固定シードで入れ替えた。[全 5,184 個の結果と時間](final.csv)、
[プロセス間の最小・最大](final.txt) も記録した。
R はタイマーの分解能を考慮し 32 回の合計を 32 で割った。
NumPy と R は配列演算と合計を使い、他は先頭から順に加算した。

| 式 | 変更前 | 通常 | JIT 有効 | Rust 同梱 libm | Node | OCaml | Python | NumPy | R |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `x.sqrt` | 15.854 | 0.367 | 0.374 | 0.370 | 0.066 | 0.061 | 1.224 | 0.043 | 0.141 |
| `x.exp` | 15.905 | 0.387 | 0.378 | 0.315 | 0.404 | 0.234 | 1.471 | 0.234 | 0.281 |
| `x.ln` | 15.264 | 0.334 | 0.339 | 0.266 | 0.361 | 0.201 | 1.534 | 0.206 | 0.313 |
| `x.atan2 (x-2.0)` | 22.961 | 0.534 | 0.515 | 0.486 | 0.583 | 0.652 | 2.560 | 0.887 | 0.938 |
| `x.sin + x.cos` | 18.431 | 0.627 | 0.602 | 0.509 | 0.789 | 0.688 | 2.746 | 0.945 | 0.781 |
| `x.pow 1.5` | 25.014 | 1.935 | 1.865 | 1.840 | 0.668 | 0.577 | 2.065 | 0.570 | 0.719 |

全試行で変更前、通常、JIT 有効、Rust の合計を binary64 として読み直した値は完全一致。
その他の比較先との最大絶対差は 2.329 × 10⁻⁹ 未満だった。数学関数や総和の順序に差がある。
Rust 側は同じ `libm` 0.2.16 の `force-soft-floats` で固定し、CPU の平方根命令や
システムの数学ライブラリを直接使ったときの時間とは異なる。
`sqrt` と `pow` は特にこの Rust 版でも Node より時間がかかる。
数 % 程度の差は並行作業による振れの範囲として扱う。

## 照合

[専用入力](samples.py) を使い、26 式それぞれ 520 要素の変換結果と、上の 6 式の
総和を検査した。負のゼロ、正負の無限大、NaN、非正規化数、丸めの境界を含む。
[通常表示](decimal.txt) と [最終出力のビット表現](hex.txt) のそれぞれで 13,526 個の値を
[比較](compare.py) した。検査用のビルドでは [出力境界](../2026-12-30-float-methods/hex.py)
だけを変え、符号や NaN の全ビットを含めて比較した。Node での Wasm Playground
`run` と `rerun`、通常・JIT の CLI、`--print-roots`、レジスタへのコンパイルを必須とした
[Script と通常・観測実行](diff.rs) を使った。観測値の `grouped` は入力生成なども含む。
総和の検査では JIT の `native_steps` が 196,608 となった。変換結果の検査では
機械語を経由しないため、別途 JIT の単体テストで全メソッドの出力ビットを照合した。

[日常処理 17 題と変形例](../2026-12-30-everyday/daily.py) でも [5,088 出力](daily.csv) を検査した。
[8 周の結果](daily.txt) では通常版の時間の幾何平均比は Python と共通の 16 題で
3.01 倍から 2.68 倍、Node と共通の 15 題で 6.09 倍から 5.44 倍。
メソッドを使わない題材にも振れがあり、全体に効果があったとは判断しない。

`3c5c137afe` にこの実装を載せ、通常版と JIT 有効版でライブラリ内の対象、
レジスタ、型検査、リスト、物理、CLI のキャッシュなどを延べ 5,661 件実行し、
失敗 0、無視 14。`cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --workspace` と `yu-core` の既定機能なしの検査も通した。
`898c5e2e79` へ載せ直し後、型の別名、行、数式、キャッシュなど 177 件を再検査した。
`5a47efadf9` 上では木のコールバックを含む 74 件を再検査した。
続く `5bccae76f2` は Lean と設計文書の変更であり、Rust と標準ライブラリのツリーが
再検査時と一致した。

## 再現

Linux、Rust 1.100.1、Python 3.14.4、NumPy 2.6.0、Node 26.14.0、OCaml 4.14.2、
R 4.5.2、wasm-bindgen CLI 0.2.130 を使用した。Python 環境には NumPy が必要。
リポジトリのルートから実行する。ビルドごとに独立した出力先を使う。

```bash
set -euo pipefail
ulimit -s 65536
e=notes/verification/2026-12-30-float-loops
s=notes/verification/2026-12-30-float-methods
d=$(mktemp -d)
bash "$e/versions.sh" "$d/src"
python3 -B "$e/samples.py" "$d/samples"
python3 -B "$s/inputs.py" "$d/floats"
for tag in base native bits; do
    manifest="$d/src/$tag/Cargo.toml"
    CARGO_TARGET_DIR="$d/$tag" cargo build --release --locked \
        --manifest-path "$manifest" -p yu-core --features syntax,pdf --bin yuami --lib
    if [[ $tag == base ]]; then continue; fi
    CARGO_TARGET_DIR="$d/$tag-jit" cargo build --release --locked \
        --manifest-path "$manifest" -p yu-core --features syntax,pdf,jit --bin yuami --lib
    CARGO_TARGET_DIR="$d/$tag-wasm" cargo rustc --release --locked \
        --manifest-path "$manifest" -p yu-playground --target wasm32-unknown-unknown \
        --lib -- -C link-arg=-z -C link-arg=stack-size=16777216
    wasm-bindgen --target nodejs --out-dir "$d/$tag-js" \
        "$d/$tag-wasm/wasm32-unknown-unknown/release/yu_playground.wasm"
    plain="$d/$tag/release"
    jit="$d/$tag-jit/release"
    js="$d/$tag-js/yu_playground.js"
    for kind in plain jit; do
        bash notes/verification/2026-12-29-word-counts/link.sh \
            "$e/diff.rs" "${!kind}" "$d/$tag-$kind-check"
    done
    mode=decimal
    if [[ $tag == bits ]]; then mode=hex; fi
    python3 -B "$e/compare.py" "$mode" "$d/samples" "$plain/yuami" "$jit/yuami" \
        "$d/$tag-plain-check" "$d/$tag-jit-check" "$js" >"$d/$mode.txt"
    diff -u "$e/$mode.txt" "$d/$mode.txt"
    bash notes/verification/2026-12-29-word-counts/link.sh \
        "$s/diff.rs" "$plain" "$d/$tag-scalar"
    python3 -B "$s/compare.py" "$mode" "$d/floats" "$plain/yuami" "$jit/yuami" \
        "$d/$tag-scalar" "$js" >"$d/scalar-$mode.txt"
    diff -u "$s/$mode.txt" "$d/scalar-$mode.txt"
done
python3 -B "$e/loops.py" generate "$d/ref"
(cd "$d/ref" && CARGO_TARGET_DIR=$PWD/target cargo build --release && \
    ocamlopt -I +unix unix.cmxa reference.ml -o reference-ml)
taskset -c 8 python3 -B "$e/loops.py" "$d/ref" 8 "$(command -v python3)" \
    base="$d/base/release/yuami" plain="$d/native/release/yuami" \
    jit="$d/native-jit/release/yuami" >"$d/final.csv"
python3 -B "$e/loops.py" report "$d/final.csv"
```

日常処理の追加照合には 2026-12-30 の外部 v2 のパスを `V2` に設定し、続けて実行する。

```bash
run=notes/verification/2026-12-30-everyday/daily.py
taskset -c 8 python3 -B "$run" "$V2" 8 all base="$d/base/release/yuami" \
    plain="$d/native/release/yuami" jit="$d/native-jit/release/yuami" >"$d/daily.csv"
python3 -B "$run" "$d/daily.csv"
```
