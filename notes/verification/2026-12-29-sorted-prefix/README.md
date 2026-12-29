# 整列済みの先頭を両方のバッファに残す

[計画](plan.md)と[隣接する値の検査](../2026-12-29-ascending-order/README.md)。
最初の逆転がある添字を p とする。先頭 p 件は同順位の順序も含めて整列済み。
幅 w の段では、`base = ⌊p / (2w)⌋ × 2w` より前で完結する組のマージを省く。
出力側でもこの区間は初期の添字列を保っている。幅を倍にした次の段では
開始位置が同じか先頭側に移るので、交換後も同じ性質を使える。
初期化と全段の処理の上限は O(n + (n − p) log n)。作業領域は O(n)。

[Blocks.lean](Blocks.lean) の `before`、`next`、`swap` は開始位置の上限、
次の段との関係、末尾を書いて交換しても先頭を保持する性質を示す。
`--trust=0` で検査し、いずれも `propext` に依存。実装全体とマージの
安定性の証明は含まない。別途 [edge.py](edge.py) が Python の安定整列と
同順位の最初・最後の位置から期待値を作る。空、同値、符号付きゼロ、
境界の手前と直後など 418 列、計 53,076 件で公開関数 `order` と `rank` を照合した。

## 最初の逆転と実時間

[両端の構成](versions.sh)、[全標本](prefix.csv)、[範囲と対の差](prefix.txt)。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`。
入力準備後、表示と全件照合の前まで。予熱 2 組、ABBA と BAAB を各 8 組混ぜた
16 組。組内平均の中央値、単位は ms。

| 列 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 末尾で逆転 | 8,192 | 3.959 | 0.866 | −78.13% | 16/16 |
| 同上 | 65,535 | 8.699 | 5.235 | −39.82% | 16/16 |
| 同上 | 65,536 | 10.192 | 4.261 | −58.19% | 16/16 |
| 同上 | 65,537 | 9.032 | 2.042 | −77.39% | 16/16 |
| p = 32,768 | 65,536 | 9.032 | 5.974 | −33.86% | 16/16 |
| p = 64,512 | 65,536 | 8.992 | 4.441 | −50.61% | 16/16 |
| 整列済み | 65,536 | 0.391 | 0.399 | +2.23% | 9/16 |
| 同順位多数 | 65,536 | 12.866 | 12.956 | +0.70% | 5/16 |
| 分散 | 65,536 | 17.826 | 18.415 | +3.30% | 7/16 |
| 降順 | 65,536 | 11.440 | 10.905 | −4.67% | 7/16 |

先頭が長く整列している 6 ケースは全組短縮。残りの 4 ケースでは再標本化した
中央 95% が 0 をまたいだ。末尾の値を条件式から剰余に替えて同じ列を作る
`wrap` でも 10.234 → 4.609 ms。計時とは別の[前](prefix-prior.txt)と
[後](prefix-all.txt)の計数で `wrap` の対象反復が 1,048,576 → 131,070 に減った。
同一の値でも条件式を使う `late` では計数時に対象反復が 0 と出る。
計数を有効にすると入力の内部表現が異なる場合があるため、時間測定時の
機械語の実行件数はこの値から推定しない。[計時](meter.tsv)は 23 起動、34.02 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-sorted-prefix
s=$v/2026-12-29-stable-order
m=$v/2026-12-29-ascending-order/measure.py
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" ascending prefix
cd "$w/joint"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(order-late-{8192,65535,65536,65537} order-{split32768,split64512,sorted,ties,scattered,down,wrap}-65536)
mkdir "$w/tasks"
python3 -B "$m" --inputs "$w/tasks" "${args[@]}"
for name in ascending prefix; do
    bash "$s/counters.sh" "$w/$name-counter" "$w/$name-jit" "$w/tasks/"*.yu
done
taskset -c 6-8 nice -n9 python3 -B "$m" 16 "$w/ascending-jit" "$w/prefix-jit" "${args[@]}" > "$w/result.csv"
python3 -B "$m" 16 "$w/result.csv"
python3 -B "$d/edge.py" "$w/public"
for f in "$w/public/"*.yu; do
    "$w/prefix-jit/yuami" run --depth 65536 "$f" > "$w/got"
    cmp "$w/got" "${f%.yu}.out"
done
```
