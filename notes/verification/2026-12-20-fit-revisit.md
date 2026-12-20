# 例 22 の数値変換、重み付け、再走査

[反復学習の検証計画](../plan/2026-12-20-data.md#例-22-の反復学習を-1-億行まで検証する)
のうち、合成表の訓練 12,288 行、評価 96 行で測定した。説明変数は 16 列、1 行に
非ゼロの説明変数が一つあり、小数点以下 6 桁で記録する。全体の学習と評価で同じ VM を使い、
[作例の本体](../../examples/22_variable_fit.yu)と[計算用モジュール](../../examples/fit_stats.yu)の変更をまとめて比較した。

## 同じ VM での作例の比較

| 例 22 | 経過時間の中央値、最小〜最大（ms） | ピーク RSS（KiB） |
| --- | ---: | ---: |
| `ac7ab3c924` | 1,224.5 （1,206.9〜1,228.8） | 118,288 |
| 変更後 | 1,000.8 （890.7〜1,014.5） | 137,052 |

中央値は 18.3% 短縮、ピーク RSS は 18,764 KiB 増加した。時間はコンパイル後にファイルを開いてから
評価を終えるまで。RSS はコンパイルを含むプロセス全体の最大である。訓練の 5 反復、係数、評価、
分類数を含む全出力がバイト単位で一致し、[既知解](../../tools/script-time/compare.py)とも照合した。
値が隣り合って繰り返される表での結果であり、密な表での改善率は未計測である。

- CSV の 1 行に `e` も `E` もなければ各欄での指数部分の分割を省く。直前と同じ文字列の説明変数は、
  その行で検査した値を用いる。ラベルと応答の変換、欠測や異常値での検査順を維持する。
- `decay` は半減回数を 8、4、2、1 回のまとまりで求める。各段で必要回数が k 以上になるのは
  その段への入力値が 0.25 × 2^(k − 1) より大きい場合である。2^(-k) を掛けた結果は 1/8 より大きく、
  指数だけの変更で正規化数の範囲に収まる。元の逐次半減と同じ値から、同じ 12 段の近似を実行し、
  各段で必要な回数だけ二乗する。[境界検査](../../crates/yu-core/tests/script_file_chunks/streaming_fit.rs)で
  半減回数が変わる 12 点と各点の直前・直後を元の畳み込みと比較する。
- どちらも既存の式、条件分岐と折り畳みからなる。核の型規則や VM 命令はこの作例変更では増えない。
  [FitSteps](../../lean/Yulang/FitSteps.lean) の級数展開の等式は半減回数の決め方まで証明していない。

## 保存行の利用と再読込み

別の比較で、変更後の作例を `--reread` の有無で交互に実行した。こちらの測定中には他のビルドと
検査も走っており、前表の絶対時間との比較には使わない。区間別の時間には計測コードの費用が入る。

| 処理 | 保存行を利用（ms） | 再読込み（ms） |
| --- | ---: | ---: |
| 目印なしの全体 | 2,272.8 （2,163.8〜2,317.9） | 7,727.5 （7,121.6〜8,623.4） |
| 目印ありの全体 | 2,439.5 （2,286.1〜2,675.6） | 9,283.1 （7,385.8〜9,400.5） |
| CSV 分割、検査、数値化、行の構築 | 566.8 （521.2〜623.3） | 3,244.4 （2,543.5〜3,257.7） |
| 訓練の原点を引く | 402.7 （373.3〜442.3） | 1,531.9 （1,226.1〜1,566.7） |
| 数値行の保存 | 73.8 （67.7〜80.3） | 0 |
| 数値行の取出し | 99.7 （94.7〜106.8） | 0 |
| 初回の列ごとの最大値等 | 379.6 （347.4〜419.9） | 362.3 （334.8〜484.5） |
| 重み付けの合計 | 238.1 （231.5〜257.2） | 2,129.8 （1,760.3〜2,282.1） |
| バッチ構築 | 356.4 （341.0〜401.2） | 958.0 （781.1〜1,045.8） |
| QR 更新 | 182.1 （177.4〜200.0） | 492.7 （431.8〜526.9） |
| 評価と出力 | 16.0 （11.7〜17.3） | 13.2 （11.6〜17.5） |

訓練表は保存時に CSV 1 走査と保存行 4 走査、再読込み時に CSV 5 走査だった。この表で損失比較は
発生しない。別に `--check` で 105 行の極端値を含む表を使い、重み付け 11 走査、損失比較 9 走査、
合計で最初の 1 回を含む 21 走査を確認した。目印の有無とデータの取得方法によらず同一の出力を得た。
次の候補は初回の数値化、原点の差引き、列ごとの最大値の更新で作る中間リストの削減である。
100 万〜1 億行、実データ、プロファイル推定と群別推論の時間は未測定。

## 再現手順

WSL2、Linux x86_64、Core i7-12700 の論理 CPU 8、rustc 1.100.1、release の `syntax` を使用。
最初の比較は 2 プロセス、区間計測は `--check` と本計測で各 1 プロセス。
予熱 1 組と順番を入れ替えた計測 3 組の中央値と範囲を記録した。処理の実行は合計 2 分以内。
VM はどちらも本変更のベクトル再利用と QR 更新を含む。比較元は依存するモジュールも同じ版から読む。

```sh
cargo build --locked --release -p yu-core --features syntax --lib
PYTHONPATH=tools/script-time python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import json, subprocess
from compare import check_fit, compile_worker, collect, summarize, training_files
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    for module in ['22_variable_fit.yu', 'fit_stats.yu', 'fit_clusters.yu']:
        (root / module).write_bytes(subprocess.check_output(
            ['git', 'show', 'ac7ab3c924:examples/' + module]))
    files = training_files(root)
    workers = {k: root / k for k in ['baseline', 'candidate']}
    for worker in workers.values():
        compile_worker(Path('target/release'), worker, 'fit.rs')
    args = dict(baseline=[*files, root / '22_variable_fit.yu'], candidate=files)
    rows = collect(workers, 8, ['fit'], 1, args, peak_rss=True)
    check_fit(workers)
    summarize(rows, ['fit'])
    print(json.dumps(rows))
PY
python3 -B tools/script-time/phases.py target/release --cpu 8 --compare --check
python3 -B tools/script-time/phases.py target/release --cpu 8 --compare
```
