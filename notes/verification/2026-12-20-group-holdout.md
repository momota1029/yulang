# 例 22 の入力、欠損行の除外、グループ分割

2026-12-20。対象は `22e0eaee10` の [例 22](../../examples/22_variable_fit.yu) の表の読取りと行の選択。
言語のリテラル、標準ライブラリ、例 21 の書式は変更していない。
[実行例](../../examples/README.md#ファイルの列数に合わせて二つのモデルを学習する)も参照。

## 行の所属と採否

`--group-split` では先頭列の前後の空白を除き、UTF-8 のバイト列を先頭から走査する。
初期値を h = 0 とし、各バイト b について h = (257h + b) mod 2147483647 とする。
最後に h mod 5 が 0 なら評価、他は訓練に割り当てる。全 ID を保持する領域は使わない。
行を並べ替えても各 ID の所属は変わらない。各側での計算順は入力順なので、
並べ替えの前後で浮動小数点の結果が完全に一致するとは限らない。

8 対 2 はグループ数の目安で、ID の分布に依存する。同じ患者や骨格の別表記を
自動では統合しない。層別化、時系列での分割、既存の 2 ファイル間の重複検査は行わない。

空欄と `NA` は既定でエラーにする。依頼に従い、`--drop-missing` の場合だけ
所属を決めた後で欠損行を両モデルから除く。欠損が複数列にあっても 1 行として数える。
ID が欠けていると所属を決められないため常にエラーとする。除外行も幅と残る値を検査する。
訓練の最初の走査と最後の評価で得た除外数だけを出力し、再読込み時の数は足さない。

説明変数と連続値の目的変数で指数表記を読めるようにする依頼に合わせ、
従来は異常終了を検査した `1e2` について、今は 100 として計算できることを検査する。
例の 10 のべき乗表を使うため指数を −12〜12 に限定した。仮数の整数部の絶対値は
10¹² 以下、小数部を付ける場合は 1〜12 桁。指数を適用した値の絶対値も 10¹² 以下とする。
ラベルには引き続き整数の 0 と 1 だけを許し、`1e0` を拒否する。

## 照合方法

リポジトリのルートで実行する。

```sh
cargo build --locked --release -p yu-core --features syntax --lib --bin yulang
release=${CARGO_TARGET_DIR:-target}/release
"$release/yulang" run examples/22_variable_fit.yu -- --group-split examples/fit-groups.csv --drop-missing
python3 -B notes/verification/2026-12-20-group-holdout.py "$release/yulang"
OPENBLAS_NUM_THREADS=1 python3 -B notes/verification/2026-12-20-fit-stability.py "$release/yulang"
python3 -B tools/script-time/phases.py "$release" --cpu 8 --check
```

[小表](../../examples/fit-groups.csv) では P004 と P009 が評価側で、他の 8 ID が訓練側。
[検査スクリプト](2026-12-20-group-holdout.py) は 1,000 行ごとに同じ ID が現れる表を作る。
これとは別に Python で ID の所属と採否を計算し、ID と指数表記を含まない 2 ファイルを作る。

| 入力 | 訓練 ID | 評価 ID | 訓練採用行 | 評価採用行 | 訓練除外行 | 評価除外行 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 同梱の 26 行 | 8 | 2 | 16 | 8 | 1 | 1 |
| 生成した 16,000 行 | 800 | 200 | 12,671 | 3,163 | 129 | 37 |

両表で、保存と再読込みの出力がそれぞれ事前に分割した表の出力に行数報告を加えたものと
バイト単位で一致した。生成した表では実行後に一時ディレクトリに入力以外のファイルが
残らないことも検査した。[既存の NumPy 照合](2026-12-20-fit-stability.md) の結果も再現した。
暦年を含む表は 8 回で収束した。一方、clinical の陽性 68 件はすべて偽陰性であり、
rare は 25 回で収束しなかった。薬学の実データ、1 億行の反復学習、速度は今回未検証。

## 回帰と証明の範囲

```sh
cargo test --locked -p yu-core --features syntax --lib -- word_tests::rotation:: word_tests::scale:: --test-threads=2
cargo test --locked --release -p yu-core --features syntax --no-fail-fast \
    --test script_file_chunks --test script_float_rows --test script_arrays -- --test-threads=2
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace
(cd lean && lake build --wfail && lake env lean --trust=0 Audit.lean)
```

単体 8 件と結合 54 件が通った。[分割の回帰](../../crates/yu-core/tests/script_file_chunks/group_holdout.rs)
では UTF-8 の ID、先頭ゼロ、CRLF、読取り境界をまたぐ行、片側が空の入力、欠損行にある
別の異常、評価行を追加しても学習結果が変わらないことを検査した。
区間計測器の `--check` は通常の 2 ファイル入力で、末尾の短いバッチ、各区間の訪問数と既知解を検査した。
整形、依存グラフ、ワークスペースの検査と Lean のビルド、公理監査が通った。
[Lean CI](../../.github/workflows/lean.yml) の `lake env lean --trust=0 --run` 24 件もローカルで実行し、すべて通った。

[GroupHoldout](../../lean/Yulang/GroupHoldout.lean) の `separate` はキーだけで決まる任意の
分割関数を使うときの訓練・評価間のキーの非重複を扱う。`visit_eq` は任意の純粋で全域な
選択・更新関数に対し、左畳み込みの結果と除外数が明示的な抽出と一致することを示す。
公理監査で両定理の依存は `propext` のみ。CSV の解析、VM の効果、スクリプトと Lean の対応、
各側の件数や推定の妥当性はこの証明に含まない。
