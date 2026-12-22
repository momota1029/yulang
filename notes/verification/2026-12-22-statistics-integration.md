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

## 公開された版での検査

`4b54332f41` の公開後に [デバッグ情報ありのビルドで見つかった問題](2026-12-22-statistics-debug.md)
を修正した。`d9b690a3b7` で [Core](https://github.com/momota1029/yulang/actions/runs/50989655476)、
[Lean](https://github.com/momota1029/yulang/actions/runs/50989655563)、
[Callback correspondence の全 6 ジョブ](https://github.com/momota1029/yulang/actions/runs/50989655537)、
[Pages](https://github.com/momota1029/yulang/actions/runs/50989655497) が通過した。

公開時に配信された `yu_playground_bg-CTWFkrck.wasm` を読み、
`compare-wasm.mjs` の 26 本で初回・再実行の標準出力を照合した。
Chromium でも [Playground](https://yulang.momota.pw/) に同じ 26 本と
`[1,2,3,4,5]` の平均、中央値、移動平均を計算する例を入力し、出力を確認した。
`multivariate.yu` には標準出力の後に式の評価値 `opt::nil` も表示された。
画面では Wasm の `roots` のうち `()` 以外の値がこのように加わる。

## 分布推定の追加分を含むローカル検査

[ワイブル分布の修正](2026-12-22-statistics-weibull.md)、
[連続分布の推定](2026-12-22-statistics-fitting.md)、
[回数とカテゴリの推定](2026-12-22-statistics-count-fitting.md) を加えた。
この節の結果には上の公開時点に含まれない機能がある。

- 同じ手順で `compare.py` の 7,837 件、`check_methods.py` の 498 メソッド、
  `check_guide.py` の 69 例が通過。配布対象 52 ファイルと登録表を照合した。
  ガイドで開く 48 モジュールから 726 関数と 1 値を束縛した。型は 43 role と 28 構造体。
- `compare-wasm.mjs` の 28 本は初回・再実行とも CLI と一致。CSV を使う 3 本は
  `compare.py` と `yulang run examples/stats/fit.yu` で検査した。出力画面は検査対象外。
- Rust の上記 2 コマンドで計 343 件が通過し、うち統計は 135 件。
  Ruff の検査と係数の再生成照合も通過した。
- `lake build --wfail`（2,659 ジョブ）、`lake env lean --trust=0 Audit.lean`、
  実行例 24 本が通過。統計の `#print axioms` 161 件を出力と照合し、上と同じ 3 公理の範囲を確認した。
- 統合先が PDF 関連の変更で `a326aa0302` に進んだため、その上で 3 コミットの差分を照合した。
  `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace` が通過。
  release 版の CLI と Wasm の SHA-256 は検査済みのものと同一だった。
  `CARGO_PROFILE_DEV_DEBUG` を外した通常の CLI ビルドと、
  `cargo test --locked -p yu-core --features syntax --test script_stats fitting:: -- --test-threads=2`
  の 11 件が通過。通常のデバッグビルドのパーサーで配布対象と実行例 31 本の構文回復は 0 件だった。
