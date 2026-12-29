# 条件付き代入の後も範囲の実行を続ける

[計画](plan.md)と[条件式の規則](../../../spec/03-expressions.md)。
`else` のない `if` が代入を実行すると、返り値として `just ()` を作る。
この値を使わない式文でも、その命令に初めて到達した時点で残りの反復が汎用実行に戻っていた。

ループの計画では中身のないタグ、単位値、または同じ反復で既に評価した一時変数の
`Name::Unused` だけを包む命令の宛先を `Unused` とする。直前の評価や書き込みは残す。
比較、添字、返り値など実際の値が必要な操作には使えず、扱えない場合には従来の経路で
その反復を実行する。

[Unused.lean](Unused.lean) の `DiscardedUnit.discard` は、失敗を保存しつつ
評価後の `Option Unit` を消去できる条件を示す。`--trust=0` で検査、公理は `propext`。
命令選択や再開を含めた実装全体は範囲外。`syntax,pdf,jit` の
`cps_runtime local_loops::` 32 件で、代入、結果の参照、途中での再開も検査した。

## 汎用実行に戻る位置と実時間

[入力](measure.py)は、条件成立時に添字を変数へ代入し、毎回現在の値を配列に保存する。
配列全体と最後の変数を照合した。[前](old-counters.txt)と[後](unused-counters.txt)の
計数は計時と別に取得。7 件おきのとき、最初に成立する添字は 3。
65,536 件で処理した反復は 3 → 65,536、そのうち機械語で動いた反復は
2 → 65,535、途中停止は 1 → 0。8,192 件では機械語を使わずに完走した。

[全標本](unused.csv)、[範囲と対の差](unused.txt)。WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、release、`syntax,pdf,jit`。[両端の構成](versions.sh)。
`say 0` と `say 1` の間で配列を作り、ループを実行する。出力と照合は区間外。
予熱 2 組、ABBA と BAAB を 12 組ずつ混ぜた 24 組。組内平均の中央値、単位は ms。

| 成立位置 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 7 件おき | 127 | 0.024 | 0.003 | −88.20% | 24/24 |
| 7 件おき | 8,192 | 1.998 | 0.143 | −92.84% | 24/24 |
| 7 件おき | 65,536 | 13.396 | 0.556 | −95.85% | 24/24 |
| 先頭 | 65,536 | 15.738 | 0.613 | −96.11% | 24/24 |
| 中央 | 65,536 | 6.432 | 0.484 | −92.48% | 24/24 |
| 最後 | 65,536 | 0.499 | 0.547 | +9.63% | 11/24 |
| 成立せず | 65,536 | 0.520 | 0.511 | −1.89% | 16/24 |

計算量は O(n)。省ける汎用実行は初めて条件が成立した位置から末尾まで。
先頭から中央までに成立する場合の差が大きく採用した。最後と不成立の 2 ケースでは
対をまとめて再標本化した中央 95% が 0 をまたぎ、改善・悪化を判断できない。
[計時](meter.tsv)は 15 起動、27.60 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-ignored-branch
s=$v/2026-12-29-stable-order
p=$v/2026-12-29-native-indexed-loops
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$p/build.sh" "$w" all unused
cd "$w/joint"
ulimit -s 65536
args=(periodic-65536 first-65536 half-65536 last-65536 never-65536 periodic-8192 periodic-127)
mkdir "$w/tasks"
python3 -B "$d/measure.py" --inputs "$w/tasks" "${args[@]}"
for name in all unused; do
    bash "$s/counters.sh" "$w/$name-counter" "$w/$name-jit" "$w/tasks/"*.yu
done
taskset -c 6-8 nice -n9 python3 -B "$d/measure.py" "$w/all-jit" "$w/unused-jit" "${args[@]}" > "$w/result.csv"
python3 -B "$d/measure.py" "$w/result.csv"
```
