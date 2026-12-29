# 比較結果を保存せず最初の位置を返す

[計画](plan.md)に基づき、整列済みの隣接対や単一の閾値を調べる経路を変更した。
[探索](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/portable/packed/search.rs)
は範囲検査後、列や定数の順方向の比較が失敗しないときだけ使う。
最初の 2 個は順に、以降は 8 個ずつ調べ、該当する組だけ先頭から調べ直す。
合致位置を k、該当なしなら k を入力長とすると比較は O(k+1)、
真偽値を保存する作業領域は入力長によらず一定になる。処理済みと見なすのは
合致位置の直前までで、該当する要素は元の実行系が再開時に扱う。

[Search.lean](Search.lean) は全域の述語について、マスクを使った結果と直接探索との一致、
境界、連結、再開位置を扱う。`--trust=0` の監査で `fused` は `propext`、
`bounded` と `resume` は `propext`、`Quot.sound`、
`append` はこれらと `Classical.choice` に依存する。
Rust の 8 要素ごとの実装や、カーネルの抽出自体は対象外。

## 選択と結果

[幅の試作](blocks.rs)は 65,536 件、1 回の時計で通常 24 回、早い一致は 100,000 回。
[比較結果](blocks.txt)で 8 件ずつの浮動小数点の全走査は 35 → 14 µs、
符号付き整数は 26 → 18 µs。先頭近くでは ns 単位で逆転したので、
最初の 2 個を残した。[入力](scan.py)の `pair` は浮動小数の隣接比較、
`early`、`middle`、`end` は一致位置の変更、`signed` は整数、
`scalar` は定数との比較、`guard` は複合条件、`order` は公開関数。

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release。
`syntax,pdf` の[通常版](plain.txt)と `jit` を加えた [JIT 版](jit.txt)。
入力作成後の `say 0` から `say 1` までを測り、表示と照合は計時外。
各 2 組の予熱後、ABBA と BAAB を各 8 組。組内 2 回の平均の中央値と、
新版の方が短い組数を示す。各結果に範囲、連続 4 組単位の再抽出
5,000 回の中央 95% 区間、[通常版](plain.csv)と [JIT 版](jit.csv)に各回の ns を残した。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `pair-127` | 0.017 → 0.017 | −0.39% | 7/16 | 0.022 → 0.024 | +6.96% | 3/16 |
| `pair-4096` | 0.006 → 0.004 | −39.75% | 16/16 | 0.013 → 0.007 | −49.91% | 15/16 |
| `pair-32768` | 0.038 → 0.022 | −42.21% | 16/16 | 0.049 → 0.028 | −43.73% | 16/16 |
| `pair-65536` | 0.077 → 0.043 | −44.33% | 16/16 | 0.396 → 0.078 | −80.23% | 16/16 |
| `pair-262144` | 0.317 → 0.173 | −45.46% | 16/16 | 0.818 → 0.266 | −67.47% | 16/16 |
| `early-65536` | 0.011 → 0.006 | −44.46% | 14/16 | 0.028 → 0.019 | −32.75% | 14/16 |
| `middle-65536` | 0.072 → 0.028 | −61.83% | 16/16 | 0.509 → 0.070 | −86.26% | 16/16 |
| `end-65536` | 0.083 → 0.045 | −45.37% | 16/16 | 0.446 → 0.081 | −81.81% | 16/16 |
| `signed-65536` | 0.094 → 0.032 | −66.06% | 16/16 | 0.260 → 0.050 | −80.60% | 16/16 |
| `scalar-65536` | 0.071 → 0.015 | −79.66% | 16/16 | 0.327 → 0.037 | −88.67% | 16/16 |
| `guard-65536` | 0.124 → 0.129 | +4.22% | 3/16 | 0.402 → 0.394 | −1.88% | 8/16 |
| `order-sorted-65536` | 0.106 → 0.054 | −49.27% | 16/16 | 0.438 → 0.080 | −81.75% | 16/16 |
| `order-down-65536` | 0.249 → 0.255 | +2.44% | 10/16 | 1.154 → 1.103 | −4.35% | 9/16 |
| `order-scattered-65536` | 29.352 → 29.349 | −0.01% | 10/16 | 10.914 → 10.752 | −1.48% | 8/16 |

[通常版の実行命令数](ir.tsv)は Callgrind で各 1 回、同じ区間に限定した。
4,096 件の `pair` は 118,410 → 55,104、`early` は 95,043 → 15,297、
`order-sorted` は 125,125 → 66,207。65,536 件の `pair` は
[JIT 版の変更前](jit-before-counters.txt)と[変更後](jit-after-counters.txt)で
`checked` は 65,535 のまま、`streamed` は 0 → 65,535。
[通常版の変更前](plain-before-counters.txt)と[変更後](plain-after-counters.txt)でも同じ差。
複合条件は従来の処理を通り、通常版は +4.22% で区間は [+2.26, +4.55]%。
短い `pair-127` の JIT 版は増減を判別できなかった。

[計時](meter.tsv)は 69 起動、75.85 秒。各入力の出力を照合し、経路は計時外の別実行で調べた。
最後の Callgrind は Valgrind のヘッダとコマンドがある環境で実行する。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-first-match
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" tworuns search
bash "$v/2026-12-29-column-scans/build.sh" "$w" tworuns search
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
rustc --edition 2024 -O "$d/blocks.rs" -o "$w/blocks"
taskset -c 8 "$w/blocks" > "$w/blocks.csv"
python3 -B "$d/scan.py" "$w/blocks.csv"
args=(pair-{127,4096,32768,65536,262144} early-65536 middle-65536 end-65536 signed-65536 scalar-65536 guard-65536 order-{sorted,down,scattered}-65536)
mkdir "$w/inputs"
python3 -B "$d/scan.py" --inputs "$w/inputs" "${args[@]}"
for mode in jit rlib; do
    for t in tworuns search; do
        bash "$d/counters.sh" "$w/$t-count" "$w/$t-$mode" "$w/inputs/"*.yu
    done
    taskset -c 6-8 python3 -B "$d/scan.py" "$w/tworuns-$mode" "$w/search-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$d/scan.py" "$w/$mode.csv"
done
ir=({pair,early,signed,scalar,order-sorted}-4096)
for t in tworuns search; do
    mkdir "$w/ir-$t"
    python3 -B "$d/scan.py" --inputs "$w/ir-$t" "${ir[@]}"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$t-rlib" "$w/ir-$t" "${ir[@]}"
done
```
