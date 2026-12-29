# 複数条件の列検査と最初の失敗

[計画](plan.md)。[一条件の走査](../2026-12-29-packed-checks/README.md)で
通常版の二条件の実行時間が再測定でも 8.00% 増えた。
[判定](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/portable/packed/search.rs)
の対象を、最終結果が初期状態のままで全域の読み取りと条件の検査しかない場合に広げた。
区間だけで結果が分かる場合は従来どおり走査を省く。それ以外で条件ごとに列を走査し、
いずれかが失敗したら元の実行順で最初から評価し直す。作業領域は列長に依存しない。
観測の `streamed` は処理した行数であり、条件ごとの読み取り回数を足していない。

[Checks.lean](Checks.lean) は全域の判定の順序交換と、全件通った場合だけ結果が一致する
という仮定の下での再試行を扱う。`--trust=0` で二つとも `propext` と `Quot.sound` に依存。
命令の分類や機械語はこの補題の対象外。
[回帰](../../../crates/yu-core/tests/cps_runtime/columns.rs)には第 1 条件が添字 510、
第 2 条件が 290 で失敗する例を置き、先に到達する 290 のエラーと先行する表示の回数を照合した。

## 計時

[入力](guards.py)の `two`、`three`、`four` は同じ実数列を異なる個数の条件で検査する。
`difference` は二列の差を使う一条件。WSL2、Core i7-12700、CPU 8、Rust 1.100.1、
release、`syntax,pdf` に JIT 版だけ `jit` を追加。キャッシュを無効化し、
入力準備と表示を除く実行を計時した。機械語生成は含む。
2 組予熱後、ABBA と BAAB 各 8 組を混ぜ、組内 2 回の平均の中央値を示す。
[通常版](plain.txt)と [JIT 版](jit.txt)には範囲と連続 4 組ずつ再抽出した変化率の
中央 95% を記した。同名の CSV が元データ。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `two-127` | 0.021 → 0.021 | +1.05% | 4/16 | 0.021 → 0.021 | −1.36% | 12/16 |
| `two-4096` | 0.009 → 0.005 | −41.33% | 16/16 | 0.008 → 0.005 | −34.55% | 16/16 |
| `two-32768` | 0.030 → 0.016 | −49.06% | 16/16 | 0.193 → 0.018 | −90.79% | 16/16 |
| `two-65536` | 0.061 → 0.030 | −49.88% | 16/16 | 0.319 → 0.063 | −80.24% | 16/16 |
| `two-262144` | 0.261 → 0.151 | −42.25% | 16/16 | 0.615 → 0.301 | −51.01% | 16/16 |
| `finite-65536` | 0.050 → 0.049 | −1.53% | 15/16 | 0.067 → 0.063 | −5.11% | 9/16 |
| `certified-65536` | 0.003 → 0.003 | −2.28% | 10/16 | 0.011 → 0.010 | −10.97% | 10/16 |
| `real-65536` | 0.014 → 0.015 | +1.35% | 6/16 | 0.022 → 0.023 | +5.20% | 5/16 |
| `three-65536` | 0.146 → 0.080 | −45.07% | 16/16 | 0.356 → 0.064 | −81.87% | 16/16 |
| `four-65536` | 0.196 → 0.094 | −51.86% | 16/16 | 0.355 → 0.087 | −75.42% | 16/16 |
| `sum-65536` | 0.033 → 0.033 | +0.19% | 6/16 | 0.042 → 0.040 | −3.46% | 11/16 |
| `difference-65536` | 0.080 → 0.094 | +18.17% | 7/16 | 0.083 → 0.092 | +11.49% | 5/16 |

[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)、
[JIT 版の前](jit-before-counters.txt)と[後](jit-after-counters.txt)で
65,536 件の二・三・四条件の `streamed` は 0 → 65,536。
JIT 版では準備を含む `compiled` が 131,055 → 65,519 に減った。
[通常版 4,096 件の動的命令数](ir.tsv)は二条件 82,905 → 57,260、
三条件 117,010 → 83,655、四条件 149,723 → 110,729。
有限性検査は 71,526 → 71,586、実数比較は 30,546 → 30,619、通常加算は 32,039 のまま。

[以前の版からの通常版](plain-origin.txt)と [JIT 版](jit-origin.txt)は一条件の走査を
導入する前の `search` と直接比較した。65,536 件の二条件は −45.60% と −84.05%。
どちらも 48 組すべてで短縮した。
一方、今回の変更だけで `difference` の中央値が初回に +18.17%、+11.49% だった。
[通常版](plain-single.txt)と [JIT 版](jit-single.txt)で各 48 組を追加し、
65,536 件では −0.67%（−1.59 から +0.23%）と +3.62%（+2.17 から +6.80%）。
4,096 件と 262,144 件ではいずれも再抽出区間が 0 を含む。
同じ再測定で二条件は −50.12%、−85.04%。
[記録](meter.tsv)は計 110 起動、191.07 秒。

## 再現

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-multiple-checks
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" search guards many
bash "$v/2026-12-29-column-scans/build.sh" "$w" search guards many
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
args=(two-{127,4096,32768,65536,262144} {finite,certified,real,three,four,sum,difference}-65536)
mkdir "$w/inputs"
python3 -B "$d/guards.py" --inputs "$w/inputs" "${args[@]}"
for mode in rlib jit; do
    for t in guards many; do
        bash "$v/2026-12-29-first-match/counters.sh" "$w/$t-count" "$w/$t-$mode" "$w/inputs/"*.yu
    done
    taskset -c 6-8 python3 -B "$d/guards.py" "$w/guards-$mode" "$w/many-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$d/guards.py" "$w/$mode.csv"
    taskset -c 6-8 python3 -B "$d/guards.py" --blocks 48 "$w/search-$mode" "$w/many-$mode" {two,three,four,finite,real,sum}-65536 > "$w/$mode-origin.csv"
    python3 -B "$d/guards.py" --blocks 48 "$w/$mode-origin.csv"
    taskset -c 6-8 python3 -B "$d/guards.py" --blocks 48 "$w/guards-$mode" "$w/many-$mode" difference-{4096,65536,262144} {finite,two}-65536 > "$w/$mode-single.csv"
    python3 -B "$d/guards.py" --blocks 48 "$w/$mode-single.csv"
done
ir=({two,three,four,finite,real,sum}-4096)
for t in guards many; do
    mkdir "$w/ir-$t"
    python3 -B "$d/guards.py" --inputs "$w/ir-$t" "${ir[@]}"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$t-rlib" "$w/ir-$t" "${ir[@]}"
done
```
