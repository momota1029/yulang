# 複数の配列の添字を検査する機械語

[計画](plan.md)。[同じ範囲ループ](../2026-12-29-indexed-loops/README.md)の実行時に、
対象列の先頭と長さを組にした表を作る。機械語は番号と読み書きの区別だけを固定し、
各列の長さを入口で取得する。負の添字を含む範囲外の読み書きでは未確定の行から再開する。
書き込み前に必要なすべての検査を終え、各出力先を呼び出しの間だけ借りる。
[実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/native.rs)。
単一の列やスカラーだけのループでも表のサイズは最大 4 項目。表の格納にヒープは使わない。

- [Binding.lean](Binding.lean) の範囲は列番号で引き直した先の値と境界。
  Lean 4.35.0 の `--trust=0` で検査し、公理は `propext` のみ。
  Cranelift の命令や Rust の借用、安全性を証明したものではない。
- [長いループの回帰](../../../crates/yu-core/tests/cps_runtime/local_loops/long.rs)で
  2 回目の入力長の変更、短い方の列への範囲外アクセス、負の添字、元のスナップショットを検査。
  [出力が配列](current.yu)の 72,768 回はすべて機械語で実行した。
  最初に試した [遅延列](lazy.yu) では答えが同じでも機械語での実行は 0 回だった。
  この版では開始時に実体を持たない列が一つでもあれば、ループ全体を通常の命令で実行する。
- Valgrind 3.26.0 の Memcheck で上記の 2 入力と添字の並べ替え 65,536 件を連続実行した。
  機械語の反復数は通常の観測と一致。エラー 0 件、確実な喪失と間接喪失は 0 バイト。
  `possibly lost` は 52,343 バイト、`still reachable` は 632,476 バイトで、
  内訳の調査はしていない。

## 計時

[全標本](buffers.csv)、[範囲と対の差](buffers.txt)、[変更前](columns-counters.txt)と
[変更後](buffers-counters.txt)のカウンタ。WSL2 の Core i7-12700、CPU 8、
Rust 1.100.1、両版とも release、`syntax,pdf,jit`。
[入力作成と全件照合](../2026-12-29-stable-order/ordering.py)は計時外。
処理ごとに実行機を作るため、初回のコード生成を含む。
ABBA と BAAB の各版 2 回の平均を組とし、予熱 2 組と本測定 24 組。各順序は 12 組ずつ。
単位は ms。[計時](meter.tsv)は 13 起動、47.68 秒。

| 処理 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 添字 | 1,024 | 0.683 | 0.707 | +3.52% | 9/24 |
| 添字 | 8,192 | 6.018 | 3.657 | −39.22% | 24/24 |
| 添字 | 65,536 | 71.999 | 17.210 | −76.10% | 24/24 |
| 値 | 65,536 | 73.143 | 17.067 | −76.67% | 24/24 |
| 中央値 | 65,536 | 74.197 | 18.348 | −75.27% | 24/24 |
| 平均順位 | 65,536 | 97.447 | 41.241 | −57.68% | 24/24 |

マージは O(n log n) のままで、同じ場所で 32,768 回分の仕事があると機械語を生成する。
1,024 件では閾値に届かず、再標本化した変化の区間は −5.19% ～ +7.96%。
65,536 件では全 1,048,576 反復のうち 917,504 回が機械語で実行された。
最初の 2 回のマージは入力または出力が遅延列で残った。
平均順位には、整列後に同じ値が並ぶ区間を見つけて書き戻す処理も残る。

## 再現

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-native-indexed-loops
s=$v/2026-12-29-stable-order
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$d/build.sh" "$w" columns buffers
cd "$w/joint"
ulimit -s 65536
args=(arg-8192 arg-65536 arrange-65536 center-65536 positions-65536 arg-1024)
taskset -c 6-8 nice -n9 python3 -B "$s/compare.py" 24 "$w/columns-jit" "$w/buffers-jit" "${args[@]}" > "$w/buffers.csv"
python3 -B "$s/compare.py" 24 "$w/buffers.csv"
mkdir "$w/n"
python3 -B "$s/ordering.py" --inputs "$w/n" 65536 arg arrange center positions
for t in columns buffers; do
    bash "$s/counters.sh" "$w/$t-counter" "$w/$t-jit" "$w/n/"*.yu "$d/"{current,lazy}.yu
done
export YUAMI_CACHE=off YULANG_CACHE=off
taskset -c 12 valgrind --tool=memcheck --smc-check=all-non-file --error-exitcode=61 \
    "$w/buffers-counter" "$d/"{current,lazy}.yu "$w/n/arg.yu"
```
