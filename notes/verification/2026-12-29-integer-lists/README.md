# 整数列の末尾再帰を小さい区間から始める

[計画](plan.md)。[実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lists.rs)
は純粋な自己末尾呼び出しに渡された整数列の残りを扱う。
位置が 4 以上の再帰を 128 回観測した時点で 64 ビット JIT の生成を試し、
以後は最初の再帰から使える。呼び出しごとに実際の引数を検査する。
可視部分の長さの上限は 2²²。最初の 8、次の 32、次の 128、以降 256 件ずつ、
作業領域の同じ場所に先頭と残りの参照を並べる。空は 0、未読は −1、
正の参照は組の直後までのバイト数。参照の型は整数と分け、負の値はロード前に弾く。

継続できるのは元の関数の再帰先の引数に未読の印が来たときだけ。
保存したほかの引数は数値で、古い区間への参照は残らない。
作業領域は呼び出し側の値と独立している。途中で対象外の値や桁あふれに当たったら
元の引数から実行する。後半での不一致を各段で再試行しない。
[Spine.lean](Spine.lean) は組の配置、読み出し、区間の再開と進行を扱う。
`--trust=0` で `empty` と `split` は `propext`、`same` と `reload` は
`propext` と `Quot.sound`、`bounds` と `progress` はさらに `Classical.choice` に依存。
`abandon` の公理依存はない。Rust・機械語生成との対応は対象外。

## 採用しなかった二つの入口

[最初の案](eager/jit.txt)は関数に入るたびに列全体を用意し、長さ 256 の先頭で
0.237 → 0.965 ms。長さの上限を超えた場合は使えなかった。
[次の案](second/jit.txt)は最初の再帰まで待ってから残りを全件読み、
先頭は 0.230 → 0.233 ms になったが、[二件目と四件目](second/short.txt)は
それぞれ 0.356 → 1.108、0.603 → 1.091 ms だった。
[一案目](eager/replay.patch)と[二案目](second/replay.patch)は測定した採用版からの差分。

## 共有した入力への 1,024 回の呼び出し

[生成器](scan.py)で列を用意し、出力と一致を照合する。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release `syntax,pdf,jit`、
キャッシュ無効。時計を含まないプログラムの準備後に、機械語の生成と入力作成を
含む実行を測る。2 組予熱後、ABBA と BAAB 各 8 組を混ぜ、組内 2 回の平均の中央値。
[全 38 件](jit.txt)には範囲と連続 4 組ずつ再抽出した変化率の中央 95% を含む。
[実測値](jit.csv)。共有環境を使い、候補間の時刻が違うので各行の前後で比較する。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `first-8` | 0.321 → 0.290 | −9.62% | 9/16 |
| `first-256` | 0.486 → 0.442 | −8.93% | 12/16 |
| `middle-8` | 0.900 → 0.791 | −12.07% | 13/16 |
| `middle-256` | 20.710 → 1.802 | −91.30% | 16/16 |
| `last-8` | 1.378 → 1.050 | −23.85% | 16/16 |
| `last-256` | 38.979 → 1.994 | −94.88% | 16/16 |
| `sum-8` | 1.140 → 0.800 | −29.88% | 16/16 |
| `sum-256` | 29.246 → 2.084 | −92.87% | 16/16 |
| `second-8` | 0.550 → 0.549 | −0.32% | 13/16 |
| `second-256` | 0.484 → 0.487 | +0.63% | 6/16 |
| `fourth-8` | 0.709 → 0.695 | −1.92% | 8/16 |
| `fourth-256` | 0.730 → 0.711 | −2.63% | 11/16 |
| `first-4096` | 0.277 → 0.272 | −1.94% | 9/16 |
| `second-4096` | 0.415 → 0.435 | +4.83% | 5/16 |
| `fourth-4096` | 0.810 → 0.739 | −8.74% | 9/16 |
| `last-4096` | 610.434 → 18.482 | −96.97% | 16/16 |
| `sum-4096` | 484.768 → 18.870 | −96.11% | 16/16 |

[観測の前](jit-before-counters.txt)と[後](jit-after-counters.txt)は全件一致した。
長さ 256 の先頭では `strict_calls` は 0、末尾では 261,120。
[境界の再測定](near.txt)は長さ 8、256、1,024、4,096 の最初の 6 位置で各 48 組。
二件目は 4 サイズで −3.11 から +0.55% で、どれも再抽出区間が 0 を含む。
長さ 8 の四件目で +3.37%（+0.02 から +7.17%）を記録した。
六件目は 4 サイズで −25.93 から −10.89%。[実測値](near.csv)。

## 提供された探索と対照

[16 組](jit-pairs.txt)では `queens` が −24.25%、`nondet` が −10.72%。
`msort` が +5.23% だったため、[48 組](repeat.txt)も調べた。
`queens` は 13.226 → 9.767 ms で 48/48 組、`nondet` は
23.656 → 20.944 ms で 44/48 組が短縮。`msort` は +1.25%、
`words` は −1.41% で最後の二つの再抽出区間は 0 を含む。
[16 組の実測値](jit-pairs.csv)と[48 組の実測値](repeat.csv)。
別に [CLI](jit-cli.txt) で 3 回起動し、各回の最初の 5 回を除いた計 30 回の
中央値は順に 13.858 → 9.847、39.033 → 30.728 ms。
[予熱を含む実測値](compare.csv)と[計時記録](meter.tsv)。
二つの試作と再測定を含め計 324 起動、408.73 秒。

## 再現

`EXAMPLES` は提供されたプログラムのディレクトリの絶対パス。
二つの試作を省く場合は `versions=(chunks)` とし、`second` の測定も省く。

```bash
set -euo pipefail
: "${EXAMPLES:?input directory}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
base=$v/2026-12-29-word-counts
d=$v/2026-12-29-integer-lists
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
versions=(eager second chunks)
for t in "${versions[@]}";do
    if [[ $t != chunks ]];then
        cp -a "$w/chunks" "$w/$t"
        git -C "$w/$t" apply --no-index --unidiff-zero "$d/$t/replay.patch"
    fi
done
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" ordinary "${versions[@]}"
cd "$w/current"
ulimit -s 65536
a=$w/ordinary-jit
for t in "${versions[@]}";do
    b=$w/$t-jit
    keys=({first,middle,last,sum}-{1,8,64,256,257})
    if [[ $t == chunks ]];then keys=({first,middle,last,sum}-{1,8,64,256,257} {second,fourth}-{8,64,256,257} {first,second,fourth,last,sum}-{1024,4096});fi
    mkdir "$w/$t-inputs"
    python3 -B "$d/scan.py" --inputs "$w/$t-inputs" "${keys[@]}"
    for dir in "$a" "$b";do
        bash "$base/link.sh" "$base/routes.rs" "$dir" "$dir-count"
        "$dir-count" counts "$w/$t-inputs/"*.yu > "$dir-counts.txt"
    done
    cmp "$a-counts.txt" "$b-counts.txt"
    taskset -c 6-8 python3 -B "$d/scan.py" "$a" "$b" "${keys[@]}" > "$w/$t.csv"
    python3 -B "$d/scan.py" "$w/$t.csv"
    taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/$t-timed" "$a/yuami" "$b/yuami" queens nondet
    taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$a" "$b" queens nondet msort words tak fib collatz > "$w/$t-pairs.csv"
    python3 -B "$base/pairs.py" "$w/$t-pairs.csv"
done
if [[ -d $w/second-jit ]];then
    taskset -c 6-8 python3 -B "$d/scan.py" "$a" "$w/second-jit" {second,fourth}-{8,64,256,257} > "$w/short.csv"
    python3 -B "$d/scan.py" "$w/short.csv"
fi
taskset -c 6-8 python3 -B "$d/scan.py" --blocks 48 "$a" "$w/chunks-jit" {first,second,third,fourth,fifth,sixth}-{8,256,1024,4096} > "$w/near.csv"
python3 -B "$d/scan.py" --blocks 48 "$w/near.csv"
taskset -c 6-8 python3 -B "$base/pairs.py" --blocks 48 "$EXAMPLES" "$a" "$w/chunks-jit" msort words queens nondet > "$w/repeat.csv"
python3 -B "$base/pairs.py" --blocks 48 "$w/repeat.csv"
```
