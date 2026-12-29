# 同じ確率、同じ標本で分位点を比較する

[計画](plan.md)に沿い、65,536 個の倍精度の有限値に対して、
Yuami の `quantiles`、R 4.5.2 の `stats::quantile(type=7)`、
NumPy 2.6.0 の `quantile` と SciPy 1.18.1 の `stats.quantile` を比較した。
後二つは `method="linear"`。Yuami と R は別プロセス、NumPy と SciPy は
同じ Python プロセスを使う。Core i7-12700、WSL2 の CPU 8 に固定し、
BLAS と OpenMP のスレッド数は 1。Yuami は release、キャッシュを切った。

入力は整数から作り 0.25 刻み、確率の分母は 32 とした。
[比較器](versus.py)は全体を別に整列して補間の重みを整数で計算し、
全要素の一致を毎回検査する。各組で予熱 5 回と本測定 10 回、順を変えて 3 周。
1 組の表につき 2,025 ベクトル、14,625 個の値を照合した。
計時は値の準備後から結果を得るまでで、関数内の検査とコピーを含み、
起動、読み込み、答えの照合と表示を含まない。
R は [実時間の差](type7.R)を使い、各計時器の分解能には差がある。

## 変更を合わせた比較

[共有前](../2026-12-29-quantile-positions/README.md)と
[短い列の選別まで](../2026-12-30-packed-thresholds/README.md)の JIT 版。
各欄は 30 件の中央値 ms。`scattered` は散在、`sorted` は整列済み、
`ties` は同値が多い入力、末尾の数は求める確率の個数。

| 入力 | Yuami 前 | Yuami 後 | R | NumPy | SciPy |
| --- | ---: | ---: | ---: | ---: | ---: |
| scattered-1 | 0.9533 | 0.2613 | 1.3976 | 0.8414 | 1.2773 |
| scattered-4 | 3.6928 | 0.8266 | 2.0685 | 0.9245 | 0.8652 |
| scattered-8 | 8.1188 | 0.9879 | 5.4936 | 1.7123 | 1.4645 |
| scattered-12 | 11.0164 | 1.3351 | 5.9828 | 1.6041 | 0.9017 |
| scattered-16 | 12.4600 | 13.1388 | 6.3999 | 1.8134 | 0.9188 |
| sorted-4 | 0.1728 | 0.1821 | 0.7867 | 0.4894 | 0.8923 |
| sorted-8 | 0.1623 | 0.1837 | 1.3691 | 0.3367 | 0.7946 |
| ties-4 | 1.7505 | 0.4592 | 1.9511 | 1.5037 | 0.9427 |
| ties-8 | 3.2788 | 1.0621 | 4.5481 | 1.6343 | 0.5872 |

[全計時](fast/raw.csv)と [範囲・四分位](fast/summary.csv)。
この組では散在 8 点で他の三つより短かったが、短い列の処理だけを
変えた [別の組](cut/summary.csv)の同条件では Yuami 1.5452 ms、
NumPy 1.4659 ms、SciPy 1.6043 ms と順が変わる。
散在 16 点で全体の安定整列に切り替わる費用が大きく、
[個数と共有範囲の比較](../2026-12-30-selected-levels/plan.md)につながった。

## 経路ごとの比較

各リンクは同じ組の順に最短、四分位、最長を記録する。
最初だけ通常版と JIT 版を比較し、以降は JIT 版同士を比較した。

- [初期の構成差](leading/summary.csv) は `picks` の通常版と JIT 版。
- [分割の共有](shared/summary.csv) は同じ CPU で別の処理が走っていた。
  [取り直した組](repeated/summary.csv)で `picks` と `common` を比較した。
- [連続する四つの値を選ぶ](wide/summary.csv)のは `common` と `step`。
- [短い末端の処理](cut/summary.csv)は `joint` と `cut`。両方に
  [8 件の境界](../2026-12-30-quantile-leaves/README.md)が入る。

[台帳](meter.tsv)は予備計測を含め 496 起動相当、693.75 秒。
結果はこの標本とマシンでの比較で、分布の異なるデータやライブラリ全体の性能を表さない。

## 再現

NumPy と SciPy を使用できる Python の絶対パスを `PYTHON` に指定できる。
[手順](replay.sh)の最後の `--expanded` は分母を 64 に変える次の実験。

```bash
bash notes/verification/2026-12-30-quantile-comparison/replay.sh
```
