# 整数範囲から一定の値の列を作る

[計画](plan.md)。[順位付け](../2026-12-29-tied-ranks/README.md)で、全件が同じ値の
ときに順位の分子を並べる処理が大きな割合を占めていた。
整数範囲を扱う既存の解析で、長さが 2 以上の範囲について、未使用の命令も含め
途中の計算をすべて検査する。写像の結果が上下端の一致する整数区間、一定の真偽値、
ビット列の分かる実数なら、その値で新しい列を初期化する。符号付きゼロを区別する。
空の列から整数を 1 個ずつ追加する畳み込みにも適用する。
入力の平行移動は従来の遅延表現を保つ。
対象は最大 2²² 要素。解析できない場合や一括確保に失敗した場合は元の経路を使う。
出力を具体化する時間と領域は O(n) のまま、要素ごとの評価を省く。

[Fill.lean](Fill.lean) の `IntervalFill.same` と `append` は
各点で同じ値を返すという仮定から、写像と末尾への追加の結果を示す。
`--trust=0` で検査し、両者とも `propext` に依存。
命令ごとの解析の健全性と Rust の配列表現は範囲外。`syntax,pdf,jit` の
`cps_runtime bounds::` 10 件で空、別名、効果、途中の失敗やオーバーフローなどを検査した。

## 遅延行列の計数

[特異値計算](../../../lib/std/bioc/singular.yu)で `zero_triangle` の
幅 4 のゼロ列も対象になった。[回帰テスト](../../../crates/yu-core/tests/cps_runtime/rectangular.rs)
が初期化を含む合計に 2,304 を期待していたため、変更後の初回に失敗した。
144 × 4 の行列と転置を個別に走らせると、各 `grouped_steps` は 1,152 → 1,156、
内数の `certified_steps` は 0 → 4 だった。初期化だけで 0 → 4 を再現し、
変更前の JIT 版、変更後の通常版・JIT 版で出力が一致した。回帰では初期化が
2 × 4 件、これに加えて行列の走査が 2 × 2 × 144 × 4 件あることを個別に検査する。

## 実時間

[両端の構成](versions.sh)、[入力と期待値](measure.py)、[全標本](fill.csv)、
[範囲と対の差](fill.txt)、計時とは別の[前](old-counters.txt)と[後](fill-counters.txt)の計数。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`。
列の作成から表示と全件照合の前まで。予熱 2 組、ABBA と BAAB を各 12 組混ぜた
24 組。組内平均の中央値、単位は ms。

| 計算 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 整数 | 127 | 0.007 | 0.001 | −91.43% | 24/24 |
| 整数 | 8,192 | 0.438 | 0.009 | −98.05% | 24/24 |
| 整数 | 65,536 | 3.754 | 0.069 | −98.16% | 24/24 |
| −0.0 | 65,536 | 3.539 | 0.065 | −98.15% | 24/24 |
| 真偽値 | 65,536 | 0.451 | 0.068 | −85.00% | 24/24 |
| 整数を追加 | 65,536 | 0.452 | 0.063 | −86.14% | 24/24 |
| 途中で値が変わる | 65,536 | 0.508 | 0.510 | +0.36% | 13/24 |
| 平行移動 | 65,536 | 0.019 | 0.018 | −5.32% | 12/24 |

対照の 2 ケースでは再標本化した中央 95% が 0 をまたいだ。
次に、[同じ入力で異なる書き方](../2026-12-29-tied-ranks/fills.py)を
変更後の処理系で比較した。[全標本](fills.csv)、[範囲と対の差](fills.txt)。
65,536 件で写像と添字での上書きはそれぞれ 0.069 と 0.446 ms、
実数の順位への変換込みで 0.655 と 1.019 ms。どちらも 16 組すべてで写像が短く、
全件同順位の場合は写像を採用した。一般の添字更新への効果は未確認。
[計時](meter.tsv)は計 30 起動、35.90 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-range-fill
s=$v/2026-12-29-stable-order
f=$v/2026-12-29-tied-ranks/fills.py
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" all fill
cd "$w/joint"
ulimit -s 65536
args=(int-65536 real-65536 bool-65536 append-65536 mixed-65536 shift-65536 int-8192 int-127)
mkdir "$w/tasks"
python3 -B "$d/measure.py" --inputs "$w/tasks" "${args[@]}"
for name in all fill; do
    bash "$s/counters.sh" "$w/$name-counter" "$w/$name-jit" "$w/tasks/"*.yu
done
taskset -c 6-8 nice -n9 python3 -B "$d/measure.py" "$w/all-jit" "$w/fill-jit" "${args[@]}" > "$w/result.csv"
python3 -B "$d/measure.py" "$w/result.csv"
taskset -c 6-8 nice -n9 python3 -B "$f" "$w/fill-jit" > "$w/fills.csv"
python3 -B "$f" "$w/fills.csv"
```
