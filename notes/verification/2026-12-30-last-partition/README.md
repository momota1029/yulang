# 小さい区間の最後まで順位を選択する

[標本数に応じた分割](../2026-12-30-selected-levels/README.md)の末端で
長さ 8 を下回っても順位の選択を続ける。長さ 1 なら既に位置が決まる。
長さ 2–3 では四分点の間隔がゼロになり、ピボットは先頭になる。
左右のどちらへ進んでもピボットと同順位の要素は次の区間から除かれる。
必要な二順位が境界にかかるときは
[隣接順位の手順](../2026-12-29-partition-readers/README.md)で答える。
累積走査の上限に達すれば安定整列に戻る。

## 記録

[試作で 1 まで続けた場合](until-1.txt)と [4 未満で整列した場合](until-4.txt)から
前者を実装。小さい列でも比較をまとめられる条件を保った。
[実装の 57 条件](jit.txt)は各 16 組、中央値同士の比の変化の中央値は −2.09%。
再標本化した範囲がゼロをまたがなかったものは短縮 13 条件、延長 3 条件。
65,536 件の散在する 48 点は 6.463 → 5.298 ms、同値の多い 25 点は
3.183 → 3.446 ms だった。この試行では 32 点を超えると確率が重なる。

[再測定](repeat.txt)と[順序を逆にした再測定](reversed.txt)は各 64 組。
表は両方とも変更前 → 変更後に並べた中央値 ms。

| 65,536 件 | 正順 | 逆順 |
| --- | ---: | ---: |
| 散在 8 点 | 1.720 → 1.621 | 1.551 → 1.411 |
| 散在 32 点 | 4.410 → 4.085 | 4.527 → 4.264 |
| 散在 48 点 | 6.133 → 5.740 | 6.528 → 5.926 |
| 同値が多い 25 点 | 3.332 → 3.353 | 2.913 → 3.068 |
| 同値が多い 32 点 | 3.680 → 3.788 | 4.178 → 4.383 |
| 同値が多い 48 点 | 5.164 → 5.262 | 6.061 → 5.443 |

散在 48 点の短縮は両方の順序で再現。25 点は両方の区間がゼロをまたいだ。
同値の多い 32 点は両方で中央値が延び、逆順では差の区間もゼロを含まない。
全体の整列に戻る同値の多い 64 点では両方の区間がゼロをまたいだ。
境界 24 入力の計 504 ベクトルと不正値 5 件の診断も照合。
[台帳](meter.tsv)は 287 起動相当、504.70 秒。診断とカウンターの確認は別に実施。

## 再現

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-last-partition
bash "$v/2026-12-29-partition-readers/replay.sh" "${d##*/}"
```

上で表示される作業先を `w` とする。

```bash
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" cut
driver=$v/2026-12-30-quantile-leaves/leaves.py
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
for end in 1 4; do
    mapfile -t keys < <(awk '{print $1}' "$d/until-$end.txt")
    taskset -c 6-8 python3 -B "$driver" "$w/cut-jit" "$w/picks/lib/std/stats/order.yu" "2-8:2-$end" "${keys[@]}" >"$w/until-$end.csv"
    python3 -B "$driver" "$w/until-$end.csv"
done
keys=({iqr,q25,q64}-ties-65536 {q8,q16,q32,q48}-{scattered,ties}-65536 repeat48-scattered-65536)
for order in repeat reversed; do
    a=groups
    b=last
    if [[ $order == reversed ]]; then a=last; b=groups; fi
    taskset -c 6-8 python3 -B "$d/repeat.py" "$w/$a-jit" "$w/$b-jit" "${keys[@]}" >"$w/$order.csv"
    python3 -B "$d/repeat.py" "$w/$order.csv"
done
```
