# 状態を変えない検査を一度の走査で終える

[計画](plan.md)。[列の範囲から結果を決められる場合](../2026-12-29-first-match/README.md)
は走査を省く経路を優先する。それでも判定できない場合に限り、出力が最初の状態のまま、
最後に検査が一つだけあり、残りが全域の読み取りと分かるときに
[最初の不一致](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/portable/packed/search.rs)
を探す。全件通れば元の状態を返し、途中で失敗したら未処理のまま解釈に戻る。
走査の費用は O(n)、判定結果の作業領域は O(1)。`x-x == 0.0` は引き算を維持する。
無限大同士の差は NaN になるため、`x == x` には置き換えられない。

[Check.lean](Check.lean) は全域の判定が状態を変えないという仮定で、
最初の失敗の有無による結果、区間の連結、失敗時の再実行を扱う。
`--trust=0` で `append` は公理なし、`firstFailure` と `replay` は
`propext`、`Quot.sound` に依存。実装との対応や浮動小数点演算そのものは対象外。
回帰テストでは値と上限を変え、無限大、NaN、不一致、先行する出力の回数、
二つの条件のうち先に失敗したものを確認する。

## 公開関数と個別の検査

[入力生成](validate.py)。`finite` には `1/(i−n/2−0.5)` を使う。
分母の区間には 0 が含まれるが実際に 0 となる整数添字はない。
`certified` は区間だけで有限性が分かり、`two` は検査が二つある。
`sum` は通常の整数加算。WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、
`syntax,pdf` に JIT 版だけ `jit` を追加。入力作成後、結果を表示する前までに
検査と必要な機械語生成を含む。2 組予熱後に ABBA と BAAB 各 8 組を混ぜ、
組内 2 回の平均の中央値を示す。[通常版](plain.txt)と [JIT 版](jit.txt)には
最小・最大と連続 4 組ずつ再抽出した変化率の中央 95% を併記した。同名の CSV が元データ。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `finite-127` | 0.000 → 0.000 | +0.43% | 9/16 | 0.000 → 0.000 | +0.19% | 8/16 |
| `finite-4096` | 0.004 → 0.004 | −11.42% | 14/16 | 0.004 → 0.003 | −13.69% | 16/16 |
| `finite-32768` | 0.025 → 0.023 | −10.72% | 15/16 | 0.153 → 0.023 | −84.87% | 16/16 |
| `finite-65536` | 0.050 → 0.045 | −10.95% | 16/16 | 0.207 → 0.050 | −75.93% | 16/16 |
| `finite-262144` | 0.226 → 0.200 | −11.56% | 15/16 | 0.428 → 0.203 | −52.58% | 16/16 |
| `real-65536` | 0.031 → 0.013 | −57.26% | 16/16 | 0.168 → 0.017 | −89.88% | 16/16 |
| `integer-65536` | 0.050 → 0.034 | −30.92% | 16/16 | 0.137 → 0.032 | −76.90% | 16/16 |
| `two-65536` | 0.053 → 0.056 | +6.72% | 2/16 | 0.220 → 0.238 | +7.92% | 6/16 |
| `difference-65536` | 0.072 → 0.050 | −30.16% | 16/16 | 0.245 → 0.055 | −77.64% | 16/16 |
| `sum-65536` | 0.042 → 0.037 | −12.09% | 11/16 | 0.027 → 0.027 | +1.40% | 3/16 |
| `certified-65536` | 0.001 → 0.001 | −0.10% | 10/16 | 0.005 → 0.005 | −7.66% | 13/16 |
| `order-sorted-65536` | 0.066 → 0.065 | −1.39% | 7/16 | 0.068 → 0.073 | +7.61% | 8/16 |
| `order-late-65536` | 0.797 → 0.807 | +1.33% | 7/16 | 0.510 → 0.509 | −0.16% | 7/16 |
| `order-down-65536` | 0.258 → 0.262 | +1.48% | 7/16 | 0.742 → 0.722 | −2.69% | 6/16 |
| `order-ties-65536` | 31.613 → 30.379 | −3.90% | 9/16 | 7.982 → 8.561 | +7.26% | 6/16 |
| `median-sorted-65536` | 0.115 → 0.114 | −1.36% | 6/16 | 0.140 → 0.133 | −4.89% | 7/16 |

127 件では丸め前の差も判別できない。65,536 件の `finite` で
[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)、
[JIT 版の前](jit-before-counters.txt)と[後](jit-after-counters.txt)を比べると
`streamed` は 0 → 65,536。JIT 版の `compiled` は列の準備を含め
131,055 → 65,519。`certified` の走査省略は維持された。
[通常版 4,096 件の動的命令数](ir.tsv)は `finite` が 75,153 → 71,526、
実数比較 48,538 → 30,553、差の判定 98,833 → 75,059。
通常加算は 32,270 のまま。二つの検査では 82,375 → 82,926 になった。

[通常版](plain-repeat.txt)と [JIT 版](jit-repeat.txt)で各 48 組を追加した。
`finite` は −8.28%、−76.99%。JIT 版で +7.26% だった同値多数の `order` は
+0.28% に縮み、再抽出区間は −1.61 から +1.03% で差を判別できなかった。
一方、通常版の `two` は +6.72% の後も +8.00%（+2.12 から +10.83%）となり、
遅くなる傾向が残った。検査が複数のときはこの経路を使わない。
追加の判定だけで差の全体を説明できるかは未確認。
[計時](meter.tsv)は 96 起動、129.12 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-packed-checks
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" search guards
bash "$v/2026-12-29-column-scans/build.sh" "$w" search guards
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
args=(finite-{127,4096,32768,65536,262144} {real,integer,two,difference,sum,certified}-65536 order-{sorted,late,down,ties}-65536 median-sorted-65536)
mkdir "$w/inputs"
python3 -B "$d/validate.py" --inputs "$w/inputs" "${args[@]}"
for mode in jit rlib; do
    for t in search guards; do
        bash "$v/2026-12-29-first-match/counters.sh" "$w/$t-count" "$w/$t-$mode" "$w/inputs/"*.yu
    done
    taskset -c 6-8 python3 -B "$d/validate.py" "$w/search-$mode" "$w/guards-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$d/validate.py" "$w/$mode.csv"
    taskset -c 6-8 python3 -B "$d/validate.py" --blocks 48 "$w/search-$mode" "$w/guards-$mode" {order-ties,order-scattered,finite,two}-65536 > "$w/$mode-repeat.csv"
    python3 -B "$d/validate.py" --blocks 48 "$w/$mode-repeat.csv"
done
ir=({finite,certified,real,difference,two,sum}-4096)
for t in search guards; do
    mkdir "$w/ir-$t"
    python3 -B "$d/validate.py" --inputs "$w/ir-$t" "${ir[@]}"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$t-rlib" "$w/ir-$t" "${ir[@]}"
done
```
