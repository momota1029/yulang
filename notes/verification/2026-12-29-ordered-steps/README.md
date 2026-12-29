# 丸めの位置を保った 2 演算の集計

[入力と判断基準](plan.md)に従って、[添字の検査後](../2026-12-29-offset-reads/README.md)にも
行ごとの計算が残る形を調べた。`3556795ff1` は `float` の値を 1 個持ち回り、
同じ長さの 2 列から 1 要素ずつ使うとき、演算と左右の位置をループの外で選ぶ。
`s+x-y` は `(s+x)-y` のまま、`s*x+y` は積を丸めてから足す。
既存の `s+(x-y)` と 1 列だけの処理はそのまま残す。
途中で検査に失敗し得る処理が他にあるときは、未使用の命令も含めて従来の制約を課す。

[Ordered.lean](Ordered.lean) の `pair` は、各行での 2 回の更新を元の順に適用することに
ついての等式である。`exposed` はそれぞれの演算で正規化を遅らせられる場合に、最後の
正規化まで遅らせられることを示す。Rust では NaN を伝播させる四則演算に限る。
空列は既存の経路が処理する。`--trust=0` と警告のエラー化を指定し、
前者の公理は `propext`、後者はなし。IEEE 演算や Rust との対応そのものは未証明。

## 計数と時間

[プログラムと期待値](ordered.py)は初期値 0.0、20 万行。`xs` は 0.25 刻み、
積を取るもう一列は ±1。Python でも同じ順序で結果を計算する。
`x = xs[i-1]`、`y = xs[i+1]`、`t` は ±1 の列の要素。
作成済みの入力を用い、コンパイルと表示を除く。
列の読み出しとスカラーの更新は含む。

| 式・処理 | 命令数 前 → 後 | 中央値 ms 前 → 後 | 変化 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| `s+y-x` | 30,293,049 → 563,262 | 2.879 → 0.299 | −89.62% | 128/128 |
| 同式、関数内の `for` | 30,294,712 → 564,932 | 2.876 → 0.303 | −89.45% | 128/128 |
| `x-(y-s)` | 30,092,500 → 962,723 | 2.951 → 0.323 | −89.06% | 128/128 |
| `s*t+y` | 30,491,005 → 560,443 | 3.315 → 0.558 | −83.16% | 128/128 |
| `s+(y-x)` | 4,373,371 → 4,373,220 | 0.226 → 0.228 | +1.10% | 68/128 |
| `s+y` | 310,593 → 310,592 | 0.140 → 0.142 | +0.94% | 64/128 |

[生データ](paired-run.csv)と[範囲・再標本化](paired-run.txt)。
[前段の測定条件](../2026-12-29-offset-reads/README.md)と同じく
CPU 8 に固定し、予熱 2 組を除く ABBA / BAAB 各 64 組。末尾 2 行の差は不明瞭。
[命令数](ir.tsv)は Callgrind による別実行。比較基準は前段の `only` で、
`paired` までこの変更のみを加えた。どの入力も `Axis::Range` なので
`zero` の不規則な行番号に対する修正は使わない。
`size` の `text` は 41,119,017 → 41,125,821 バイト。
[起動記録](meter.tsv)は 25 起動、合計 70.51 秒。

各演算の種類と左右の位置を変えた全 64 通りで、各行までの結果を
従来の単一演算とビット単位で照合した。負のゼロ、非正規化数への境界、
無限大、NaN、乗算と加算を融合すると値が変わる入力、列の長さの不一致を含む。
試作の対象単体 38 件と列関連の結合テスト 46 件が通過。

## 再現

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
c=$v/2026-12-29-column-scans
d=$v/2026-12-29-ordered-steps
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" only paired
cd "$w/finish"
nice -n9 taskset -c 6-8 python3 -B "$d/ordered.py" 128 "$w/only-rlib" "$w/paired-rlib" > "$w/pair.csv"
python3 -B "$d/ordered.py" 128 "$w/pair.csv"
for t in only paired; do
    mkdir "$w/$t-ir"
    python3 -B "$d/ordered.py" --inputs "$w/$t-ir" 200000
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" neighbors local reverse product pairs single
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{only,paired}"-ir"
```
