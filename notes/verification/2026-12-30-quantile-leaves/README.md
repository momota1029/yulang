# 目的の順位が残る区間だけをさらに分ける

[計画](plan.md)に沿い、選択の末端で 128 件未満を整列していた条件を
8 件未満に変えた。必要な順位が隣接していたら境界の両側も読む。
[位置の読み替え](../2026-12-29-partition-readers/Adjacent.lean)は変わらない。
累積で元の要素数の 8 倍までしか走査せず、予算を超える区間は安定整列に戻る。
最悪の場合の計算量は O(n log n)。

[公開 API の通常版](plain.txt)と [JIT 版](jit.txt)は
[共通手順](../2026-12-29-partition-readers/README.md)の 41 条件を測った。
65,536 件の中央値 ms を示す。

| 入力 | 通常版 | JIT 版 |
| --- | ---: | ---: |
| 散在 8 点 | 8.016 → 5.103 | 8.213 → 5.179 |
| 散在 12 点 | 13.737 → 8.561 | 14.708 → 9.638 |

同値が多い場合はピボットの位置で終了しやすい。
JIT 版の同値 8 点は 3.793 → 3.626 ms、16 組中 9 組で短縮。
散在と同じ効果があるとは言えない。
どちらも 504 個のベクトルと 5 件の診断が一致した。
[台帳](meter.tsv)は試作を含め 294 起動相当、462.62 秒。

## 再現

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-quantile-leaves
bash "$v/2026-12-29-partition-readers/replay.sh" "${d##*/}"
```

[試作](leaves.py)は条件を展開して固定の実行系で測る。
[最初の比較](first.txt)は 128 件と 4 件の境界を比べた。
[再測定](baseline.txt)、[8 件の候補](bounded.txt)、
[隣接する候補](above.txt)も記録した。下記は手順の出力先を `w` とし、
旧条件と採用条件の両方を同じ入力で実行する例。
`picks` がない場合は JIT 版のビルド手順で追加する。

```bash
if [[ ! -e $w/picks-jit/yuami ]]; then
    bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" picks
fi
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
taskset -c 6-8 python3 -B "$d/leaves.py" "$w/picks-jit" "$w/picks/lib/std/stats/order.yu" 2-128:2-8 $(awk '{print $1}' "$d/bounded.txt") >"$w/bounded.csv"
python3 -B "$d/leaves.py" "$w/bounded.csv"
```
