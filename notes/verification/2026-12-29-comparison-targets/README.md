# 比較演算と分岐先を計画に保存する

[計画](plan.md)。[比較の連結](../2026-12-29-loop-comparisons/README.md)で残っていた
実行時の型と演算の判定を、反復の前に一度だけ行う。整数と実数でそれぞれ等号と
未満を区別する。大なりの場合だけ、両辺の評価後に値の読み出し先を入れ替える。
実数は IEEE の比較をそのまま使う。順序のない NaN の扱いを保つため、大小を
否定で表さない。反転結果の保存先には入力専用の 0 を使えない。
`Option<NonZeroU8>` で有無を表し、16 ビットの前方分岐先を別に持つ。

[Comparison.lean](Comparison.lean) の `same` は比較式の等価性、
`observed` は例外を含む両辺の評価順を対象とする。`--trust=0` で検査し、
前者は公理なし、後者は `propext` と `Quot.sound` に依存。
実装のメモリ配置、実数演算と Lean の対応は証明範囲外。
`syntax,pdf,jit` の `cps_runtime local_loops::` 29 件を検査した。
符号付きゼロ、無限大、NaN、両順序を含む 20 行と、これを繰り返した
32,780 行で、条件と後続の参照を照合した。

## 実時間と命令数

[全標本](targets.csv)、[範囲と対の差](targets.txt)。WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、release、`syntax,pdf`、JIT 無効。[両端の構成](versions.sh)。
入力準備後から表示と全件照合の前まで。予熱 2 組。ABBA と BAAB を 12 組ずつ
混ぜた 24 組について、組内で平均し中央値を求めた。単位は ms。

| 処理 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 添字 | 1,024 | 0.400 | 0.359 | −10.20% | 24/24 |
| 添字 | 8,192 | 3.959 | 3.560 | −10.08% | 24/24 |
| 添字 | 65,536 | 40.212 | 35.463 | −11.81% | 24/24 |
| 値 | 8,192 | 4.024 | 3.637 | −9.62% | 24/24 |
| 中央値 | 8,192 | 4.014 | 3.590 | −10.56% | 24/24 |
| 順位 | 8,192 | 5.928 | 5.562 | −6.17% | 23/24 |

1,024 件での Callgrind の実行命令数は
[7,663,752](../2026-12-29-loop-comparisons/ir.tsv) から [6,397,446](ir.tsv) に
16.52% 減少した。入力検査だけの対照では 9,919 → 9,920。計算量は O(n log n) のまま。
各変更の寄与は分離していない。実時間と命令数の双方で改善があり採用した。
[計時](meter.tsv)は 17 起動、27.88 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-comparison-targets
s=$v/2026-12-29-stable-order
p=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$p/build.sh" "$w" guards targets
cd "$w/joint"
ulimit -s 65536
args=(arg-1024 arg-8192 checked-8192 arrange-8192 center-8192 positions-8192 arg-65536)
taskset -c 6-8 nice -n9 python3 -B "$s/compare.py" 24 "$w/guards-rlib" "$w/targets-rlib" "${args[@]}" > "$w/result.csv"
python3 -B "$s/compare.py" 24 "$w/result.csv"
mkdir "$w/ir"
python3 -B "$s/ordering.py" --inputs "$w/ir" 1024 arg checked
bash "$p/ir.sh" "$w/targets-rlib" "$w/ir" arg checked
```
