# Yulang2 と Yulang3 の Wasm 実行時間

2026-12-14 JST。編集後の再コンパイルと、同じコードの再実行を分けて比較した。
旧版は `d4c8bc8fc` の playground 用の軽量な標準ライブラリ、新版は `c1a0e7f10`。
両方とも release ビルド。単位は 1 回あたりの µs、表は中央値（最小–最大）。

| プログラム | 入力 | Yulang2 軽量版 | Yulang3 |
|---|---|---:|---:|
| console | 編集 | 20710.16 (19743.24–20966.39) | 432.24 (262.71–3612.27) |
| list-update | 編集 | 110141.01 (104094.12–127119.75) | 1161.49 (862.94–2694.76) |
| effects | 編集 | 43727.22 (35937.98–49686.54) | 1764.83 (670.40–4114.77) |
| types | 編集 | 22966.05 (22042.39–23137.73) | 1088.89 (605.38–4012.19) |
| console | 再実行 | 15.38 (9.61–16.57) | 2.99 (2.93–4.34) |
| list-update | 再実行 | 26.02 (16.51–26.90) | 3.73 (3.67–10.68) |
| effects | 再実行 | 42.97 (9.62–79.03) | 11.39 (4.63–19.01) |
| types | 再実行 | 38.04 (25.24–44.19) | 4.32 (3.61–100.16) |

編集の 4 例と console、list-update の再実行で、観測したばらつきよりも大きな短縮があった。
effects と types の再実行は範囲が重なる。今回の測定だけでこの 2 例の差は判断しない。

## 計測範囲

- [比較スクリプト](scripts/compare.mjs) は Node.js の同じプロセスで各版の
  Wasm を一度コンパイルし、組ごとに新しいインスタンスを作る。最初の console の呼び出しは計測外。
  予熱 1 組を除き 3 組を集計し、各組で新旧の順を入れ替え、入力順も回転した。
- 1 組の編集は同じソースの整数を 5 通りに変えて 1 回ずつ実行する。
  再実行は最後のソースで 32 回。同じソースのとき、旧版は安全と判定した結果を
  再利用できる。新版は直前の実行イメージを再利用し、VM を毎回実行する。
- 入力は 4 例とも旧版で配布された文字列と同じ。JS から Wasm に文字列を渡して
  結果を JS オブジェクトに戻すまでを測る。標準出力は毎回、旧版の `Out n` も含めて
  各版の形式で検査した。照合は計測区間外。公開型、評価欄、診断の完全な一致は調べていない。
- 旧版の通常ビルドは全標準ライブラリの生成が 10 分を超え、使用メモリが
  4 GiB を超えて増え続けたため中止した。[比較用の変更](scripts/legacy-profile.py)は
  一時ディレクトリ内だけで全標準ライブラリの生成と埋め込みを省き、
  その参照時に停止させる。軽量版の生成と実行には元のコードを使う。
  4 例はすべてこの範囲で完結した。旧版全体のダウンロード、起動、
  画面表示、入力に伴う再描画、ネットワーク、ファイル入出力は評価していない。
- Core i7-12700、WSL2 Linux x86-64、rustc 1.100.1、Node.js 26.14.0、
  論理 CPU 8。計測は 1 プロセス、初期化から最終検査まで 5.77 秒。
  別に、旧版の行番号付き出力を検出した事前の検査で 1 回、予熱中に終了した。
  1 サイズだけの測定であり、プログラムの規模に対する外挿はしない。

## 再現

[ビルド手順](README.md)で新版を生成後、リポジトリ直下で実行する。
以下の `git archive` は旧版を作業ツリーと別の一時ディレクトリに展開する。

```sh
set -eu
root="$PWD"
d=$(mktemp -d)
mkdir "$d/legacy"
git archive d4c8bc8fc Cargo.toml Cargo.lock crates lib | tar -x -C "$d/legacy"
cargo install --version '=0.2.125' --locked --root "$d/tools" --bin wasm-bindgen -j2 wasm-bindgen-cli
(
    cd "$d/legacy"
    python3 "$root/web/playground/scripts/legacy-profile.py"
    RUSTFLAGS='-C link-arg=-z -C link-arg=stack-size=67108864' cargo build --locked --target wasm32-unknown-unknown --release -p wasm --lib -j2
    "$d/tools/bin/wasm-bindgen" --target web --out-dir "$d/old-js" target/wasm32-unknown-unknown/release/wasm.wasm
    echo '{"type":"module"}' > "$d/old-js/package.json"
)
taskset -c 8 node web/playground/scripts/compare.mjs "$d/old-js" > "$d/measurements.jsonl"
```
