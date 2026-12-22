# 統計ライブラリの統合検査（2026-12-22）

[利用ガイド](../../examples/stats/README.md)のコード例から、CLI と Playground の実行結果までを調べた。
[当初の 250 関数](2026-12-22-statistics.md)を含む。各機能の数式と個別検査は
[メソッドと role](2026-12-22-statistics-methods.md)など、同じ日付の各記録を参照。

## 再現手順

ルートで実行する。`target` を分離するときは以下の `out` をそのディレクトリに合わせる。
Python や R の比較ライブラリは利用する検査にだけ必要となる。

```sh
out="${CARGO_TARGET_DIR:-target}"
cargo build --release --locked -p yu-core --features syntax --bin yulang
cli="$out/release/yulang"
python3 -B tools/stats/check_guide.py "$cli"
python3 -B tools/stats/check_methods.py "$cli"
"$cli" run examples/stats/fit.yu
python3 -B tools/stats/normal_coefficients.py --check
python3 -B tools/stats/compare.py "$cli" --r-packages --statsmodels --grid --sklearn --mpmath
```

| 検査 | 環境と比較対象 |
| --- | --- |
| `check_guide.py`、`check_methods.py` | Python 標準ライブラリ。ガイドの例と公開名、メソッド呼び出しと対応する関数の表示を比較 |
| `compare.py` の基本検査 | NumPy 2.5.5 と SciPy 1.18.1。数値と配列の形を比較 |
| `--r` | R 4.5.2。`airquality`、`--sklearn` 併用時の `iris` は CSV を一時生成 |
| `--r-packages` | `--r` を含む。boot 1.3-32、MASS 7.3-65、nortest 1.0-4、survival 3.8-6 |
| `--statsmodels`、`--sklearn` | statsmodels 0.15.0、pandas 3.1.2、scikit-learn 1.10.0 |
| `--grid` | 分布の裾・分位点、正規性検定、適合度の範囲を拡大 |
| `--mpmath`、`normal_coefficients.py` | mpmath 1.4.1 による[独立な積分](2026-12-22-statistics-concentrated.md)と[正規分布の逆関数の係数](2026-12-22-statistics-quantile.md)の再生成 |

[Playground の Wasm ビルド](../../web/playground/scripts/build-wasm.sh)と同じスタック設定で、
生成先を検査用に分けた。`wasm32-unknown-unknown`、wasm-bindgen 0.2.130、Node.js 26.14.0 を使用。

```sh
cargo rustc --locked -p yu-playground --target wasm32-unknown-unknown --lib --release -- \
    -C link-arg=-z -C link-arg=stack-size=16777216
wasm-bindgen --target web --out-dir "$out/stats-web" \
    "$out/wasm32-unknown-unknown/release/yu_playground.wasm"
node tools/stats/compare-wasm.mjs "$cli" "$out/stats-web"
```

## 結果と範囲

- 配布対象の Yulang ファイル 50 個を Rust の二つの登録表に照合した。
  `pub use` と型の中のメソッドを除く公開名は 697 関数と `empty_moments`、
  40 role、26 構造体。ガイドで開く 46 モジュールを同時に読み込み、全 698 値を別名に束縛できた。
  ガイドの Yulang 例 63 件が実行でき、既定メソッド 469 種の出力が対応する関数と一致した。
- 数値等の比較は 7,197 件通過。`Suite.run` は形を照合し、既定の許容差は相対 2×10⁻¹⁰、
  絶対 2×10⁻¹²。一つの配列は要素ごとに照合して 1 件と数えた。裾の確率や近似検定等では
  [検査ごと](../../tools/stats/compare.py)に許容差を設定した。すべての入力に対する誤差保証ではない。
- 外部ファイルを使わない 26 本は Wasm の `run`、`rerun` と CLI の標準出力が全件一致した。
  CSV 入力の `airquality.yu` と `iris.yu` は数値照合、`fit.yu` は CLI で RMSE 1 と
  正解率 0.75 を確認した。ブラウザの画面操作は対象外。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` が通過。
  `ruff check tools/stats` と `ruff format --line-length 100 --check tools/stats` は 0.17.8 を使用。
- 統計 123 件を含む Rust の対象テスト 331 件が通過。次の 2 コマンドの合計。
  ワークスペースの全テストは実行していない。

```sh
cargo test --locked -p yu-core --features syntax --lib \
    bundled_mark_trees_match_standard_parse -- --test-threads=1
cargo test --locked -p yu-core --features syntax \
    --test script_stats --test script_arrays --test script_methods --test script_modules \
    --test script_text --test script_lists --test editor --test editor_members -- --test-threads=4
```

## 核と実行例

`lean/` で `lake build --wfail`（2,657 ジョブ）、`lake env lean --trust=0 Audit.lean`、
[Lean CI](../../.github/workflows/lean.yml) が指定する `lake env lean --trust=0 --run` 24 本が通過した。
統計に追加した 139 件の `#print axioms` を出力と照合した。各依存は `propext`、
`Classical.choice`、`Quot.sound` の範囲内である。これらは各記録の条件の下での
代数的性質や集計の関係を扱う。統計ライブラリ全体の数値精度、検定の分布、
Yulang と Rust の対応全体を保証するものではない。

## 共有先の更新後の照合

最初の統合検査後に `origin/main` へリストの走査などの変更が入り、`8a014fd4bd` の上で
Rust の対象 331 件、ガイド、メソッド、数値、Wasm 比較を再実行した。
次の `4bf8429dad` までの更新は PDF の依存条件と出力例に限られる。
その上に同じ 25 コミット分の差分を移し、各差分と全体の差分を照合した。
`cargo build` と `cargo rustc` で対象を再確認し、検査済みの CLI と
`yu_playground.wasm` の SHA-256 が一致した。Lean のソース・CI 指定にも差分はない。
Core CI の 3 コマンドと `concentrated::`、`methods::` の対象テストは再度実行した。

共有先で起きていた PDF の Wasm 用ビルド失敗は
`63adceaba6` と `dbbba17f18` で修正済み。次の検査は通過し、
`japanese_family` の未使用警告が 1 件あった。統計の変更には PDF の修正を含めていない。

```sh
YUMARK_PREVIEW_EXAMPLE=article cargo check --locked --target wasm32-unknown-unknown \
    -p yu-core --features syntax,pdf,yu-syntax/playground-stack,preview-cache --example yumark_preview
```
