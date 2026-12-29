# 分岐のある整数再帰で子の先頭と親の残りを共有する

[計画](plan.md)。[リストを読む再帰](../2026-12-29-integer-lists/README.md)の
実行系に、[先頭への追加と子の呼び出し](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/cycles/lower/calls.rs)
を加えた。対象は閉じた関数で整数引数と一つの整数リストを持ち、非末尾の自己呼び出しがあるもの。
自己呼び出し以外では、同じ残りの回数を使って判定する純粋な末尾再帰の補助関数だけを許す。
型が合う全経路を命令から生成できる場合に限り、512 回目の入口から使用する。
デバッグと観測、非対応の命令や保護は通常経路に残す。

一時的な先頭は、子の結果を待つ親の領域の末尾 2 語を借りる。
戻り先と保持する引数が収まることを検査した後で書き込み、末尾の自己呼び出しや
親の保存領域に未確定の追加が残る経路は採用しない。
既存の入力はスタックの上限より後に最大 256 要素を全て置き、
読み取り専用の区間の再充填とは分ける。
[私有のスタック](../2026-12-29-branch-stack/README.md)の深さと実行回数の制限に従い、
失敗時は結果を外に出さず元の引数でやり直す。
[Prepend.lean](Prepend.lean) は親側にある参照の保存、新しい先頭、兄弟間の再利用、
保存する値との非交差と再試行ごとの上限の減少を扱う。`--trust=0` で `keep` は公理なし、`child` と `sibling` は
`propext`、`disjoint` と `retry` は `propext`、`Classical.choice` と `Quot.sound` に依存。
機械語と実装の対応全体は対象外。

## 計時

[生成器](branch.py)。WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release `syntax,pdf,jit`、
キャッシュ無効。計時のないプログラムの準備後に機械語生成を含む実行を測る。
2 組予熱後に ABBA と BAAB 各 8 組を混ぜ、組内 2 回の平均の中央値。
[要約](jit.txt)には範囲と連続 4 組ずつ再抽出した変化率の中央 95% を含む。
[実測値](jit.csv)。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `visit-4` | 0.018 → 0.018 | +0.32% | 6/16 |
| `visit-8` | 0.634 → 0.631 | −0.48% | 7/16 |
| `visit-9` | 1.175 → 1.444 | +22.84% | 0/16 |
| `visit-10` | 1.584 → 1.245 | −21.41% | 13/16 |
| `visit-11` | 2.071 → 1.113 | −46.27% | 16/16 |
| `visit-12` | 4.096 → 1.310 | −68.02% | 16/16 |
| `visit-14` | 17.988 → 1.710 | −90.50% | 16/16 |
| `visit-17` | 136.814 → 3.962 | −97.10% | 16/16 |
| `member-4` | 0.016 → 0.016 | +2.73% | 6/16 |
| `member-8` | 0.040 → 0.040 | −0.76% | 9/16 |
| `member-12` | 0.117 → 0.123 | +4.43% | 6/16 |
| `member-14` | 0.201 → 0.202 | +0.28% | 10/16 |
| `queens-4` | 0.055 → 0.055 | +0.39% | 6/16 |
| `queens-6` | 0.800 → 0.842 | +5.23% | 9/16 |
| `queens-7` | 2.927 → 2.728 | −6.78% | 13/16 |
| `queens-8` | 10.173 → 2.784 | −72.63% | 16/16 |
| `queens-9` | 47.858 → 3.776 | −92.11% | 16/16 |
| `queens-10` | 220.553 → 18.565 | −91.58% | 16/16 |
| `queens-11` | 1323.150 → 280.487 | −78.80% | 16/16 |
| `first-8` | 0.263 → 0.269 | +2.23% | 4/16 |
| `first-256` | 0.412 → 0.427 | +3.83% | 2/16 |
| `last-8` | 0.696 → 0.700 | +0.49% | 10/16 |
| `last-256` | 1.802 → 1.847 | +2.50% | 6/16 |
| `sum-8` | 0.604 → 0.617 | +2.05% | 6/16 |
| `sum-256` | 1.780 → 1.893 | +6.36% | 6/16 |

## 短い探索と大きな探索

[初版](early/jit.txt)は 128 回の入口を観測してコンパイルし、実行回数の上限に
達しても以後この関数を通常経路で実行した。6 クイーンで 0.670 → 1.078 ms、
10 クイーンで 220.045 → 210.287 ms。前者では初回生成費を回収できず、
後者では大きな枝での失敗が小さい枝の処理まで止めていた。

[呼び出し数の別計算](count.py)は各候補と既存の駒を順に調べ、
空の列を調べる最後の判定も数える。[結果](count.csv)の `entries_from_2` は
最初の候補を処理した後の残り。10 クイーンは 1,375,906、11 クイーンは
7,660,312 で、どちらも 1 回分の上限 1,048,576 を超える。
小さい木は 512 回まで生成を待ち、大きい木では上限に当たったときだけ
コードを保留する。次回は許容する残り深さを 1 以上減らし、より深い入口で
新たに実行する。保留は最大 8 回。桁あふれや深さ不足では再試行しない。
同じ入力の基準版はどちらの測定にも含めた。

[初版の各組](early/jit.csv)と[元に戻す差分](early/replay.patch)。
`visit` は二分岐の末端で先頭を追加した列を走査し、`member` は既に含む値を再び加えない。
`queens` は提供された入力から盤の大きさを変える。末端で元の列を使う走査は独立した対照。

[境界を 48 組で再測定](near.txt)した[各組](near.csv)では 6 クイーンは
0.581 → 0.581 ms、7 クイーンは 3.009 → 2.477 ms、10 クイーンは
300.950 → 24.651 ms。二分木の深さ 8 は −1.02% に戻ったが、9 は
0.744 → 1.019 ms（+37.08%、短縮 1/48）、10 は 1.121 → 0.992 ms。
生成を遅らせても、ちょうど生成に届く入力ではその費用を回収できない。

## 提供されたプログラム

計時行を除いた[本体の 16 組](jit-pairs.txt)と[各組](jit-pairs.csv)、
[48 組の再測定](repeat.txt)と[各組](repeat.csv)。
再測定の 8 クイーンは 13.814 → 2.799 ms（−79.74%、短縮 48/48）。
非決定性のある探索は −2.12%、`tak` は −1.09%、`fib` は +0.18%、
`trees` は +3.09%、`msort` は +0.73%、`words` は −0.72% で、
これらの再抽出範囲は 0 を含む。

[同じ実行中の繰り返し](jit-cli.txt)は 3 起動ずつ、各 5 回予熱後の 10 回、
計 30 回の中央値。[各回](compare.csv)。8 クイーンは 13.485 → 0.151 ms。
初回の生成費はこの区間に入らない。[初版](early/jit-cli.txt)と[各回](early/compare.csv)。
[観測付き](jit-before-counters.txt)の結果と呼び出し数は
[変更後](jit-after-counters.txt)と同じ。観測時にはこの機械語を使わない。
[計測](meter.tsv)は 194 起動、合計 412.73 秒。

## 再現

`EXAMPLES` は提供されたプログラムのディレクトリの絶対パス。
初版の再測定を省く場合は `versions=(search)` に替える。

```bash
set -euo pipefail
: "${EXAMPLES:?input directory}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
base=$v/2026-12-29-word-counts
d=$v/2026-12-29-prepend-frames
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
versions=(early search)
for t in "${versions[@]}";do
    if [[ $t != search ]];then
        cp -a "$w/search" "$w/$t"
        git -C "$w/$t" apply --no-index --unidiff-zero "$d/$t/replay.patch"
    fi
done
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" chunks "${versions[@]}"
cd "$w/current"
ulimit -s 65536
a=$w/chunks-jit
for t in "${versions[@]}";do
    b=$w/$t-jit
    keys=({visit,member}-{4,8,12,14} queens-{4,6,7,8,9,10} {first,last,sum}-{8,256})
    if [[ $t == search ]];then keys=(visit-{4,8,9,10,11,12,14,17} member-{4,8,12,14} queens-{4,6,7,8,9,10,11} {first,last,sum}-{8,256});fi
    mkdir "$w/$t-inputs"
    python3 -B "$d/branch.py" --inputs "$w/$t-inputs" "${keys[@]}"
    for dir in "$a" "$b";do
        bash "$base/link.sh" "$base/routes.rs" "$dir" "$dir-count"
        "$dir-count" counts "$w/$t-inputs/"*.yu > "$dir-counts.txt"
    done
    cmp "$a-counts.txt" "$b-counts.txt"
    taskset -c 6-8 python3 -B "$d/branch.py" "$a" "$b" "${keys[@]}" > "$w/$t.csv"
    python3 -B "$d/branch.py" "$w/$t.csv"
    taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/$t-timed" "$a/yuami" "$b/yuami" queens nondet
    taskset -c 6-8 python3 -B "$base/pairs.py" "$EXAMPLES" "$a" "$b" queens nondet msort words tak fib collatz mandel trees > "$w/$t-pairs.csv"
    python3 -B "$base/pairs.py" "$w/$t-pairs.csv"
done
python3 -B "$d/count.py"
taskset -c 6-8 python3 -B "$d/branch.py" --blocks 48 "$a" "$w/search-jit" visit-{8,9,10,11,14} queens-{6,7,8,10} > "$w/near.csv"
python3 -B "$d/branch.py" --blocks 48 "$w/near.csv"
taskset -c 6-8 python3 -B "$base/pairs.py" --blocks 48 "$EXAMPLES" "$a" "$w/search-jit" queens nondet tak fib trees msort words > "$w/repeat.csv"
python3 -B "$base/pairs.py" --blocks 48 "$w/repeat.csv"
```
