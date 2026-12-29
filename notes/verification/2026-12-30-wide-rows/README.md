# 一段が機械整数を超えたときの再計算

[整数の再帰](../2026-12-30-integer-subproblems/README.md) は各段を符号付き
64 ビットで照合する。途中の演算が範囲を外れると木の走査を再開するため、
`fib 92` と `fib 93` の間に大きな差が生じていた。
元の呼び出しをそのまま残し、同じ葉、二つの移動量、結合順、深さの検査で
多倍長整数としてもう一度試す。成功時だけ通常の復帰処理に結果を渡す。

この段階では深さは最大 128、途中の整数は最大 4,096 ビットに制限した。
掛け算では一段で結果のビット数が倍になることがあり、上限は試行のみに適用する。
[CheckedJoin.lean](CheckedJoin.lean) の `retry` はどちらの計算が
成功した場合も元の結合の値であることを扱う。`--trust=0` で確認し
`#print axioms` では依存公理なし。コンパイル後の命令列の認識、配列操作、
深さと復帰処理の対応全体は証明の外にある。

## 比較

入力を変えた [27 件の結果](jit.txt)と[測定値](jit.csv)を記録した。
JIT 版で 2 組の予熱後に 16 組、同じ入力の答えを照合した。

| 入力 | 前 ms | 後 ms | 短縮した組数 |
| --- | ---: | ---: | ---: |
| `fib 30` | 0.001 | 0.001 | 9/16 |
| `fib 92` | 0.001 | 0.001 | 6/16 |
| `grow 6` | 0.005 | 0.001 | 16/16 |
| `grow 10` | 0.099 | 0.007 | 16/16 |

別に大きな入力を含む 22 件を [生成器](../2026-12-30-integer-subproblems/tree.py)の
異なる計算と照合した。`fib 93` は前段で起動を含む 4 秒の上限に達した。
この版では `fib 93` と `fib 129` がともに起動込み 0.03 秒の単発観測。
制限時間に達した事例を速度比の計算には使わない。`grow 12` は多倍長の上限を
超えた後も正答する。これらの大きな入力では全木の観察実行を行わない。
[計測台帳](meter.tsv)はこの版での計測分 78 起動相当、約 66 秒。

[標準アロケータの検査](check.rs)による [Memcheck](memory.txt) は 22 件の結果が
全て一致し、無効なアクセスと確定・間接リークの報告は 0。終了時に
`possibly lost` 12,717 バイトと `still reachable` 110,868 バイトが残る。
コンパイルや Prelude の構築を含むプロセス全体の集計で、これらの解放の有無は未確定。

## 再現

`EXAMPLES` は元の比較用プログラムの絶対パス。オフライン用のビルド依存が必要。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-wide-rows
prior=$v/2026-12-30-integer-subproblems
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && lake env lean --trust=0 -DwarningAsError=true -R "$prior" -o "$w/IntegerSubproblems.olean" "$prior/IntegerSubproblems.lean" &&
  LEAN_PATH="$w" lake env lean --trust=0 -DwarningAsError=true "$d/CheckedJoin.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" layer wider
ulimit -s 65536
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
cd "$w/current"
keys=(fib-{2,6,12,18,27,30,47,92} equal-{6,12,18} {rise,mix,move,reverse}-{8,18,28} grow-{4,6,7,10})
taskset -c 6-8 python3 -B "$prior/tree.py" "$w/layer-jit" "$w/wider-jit" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prior/tree.py" "$w/jit.csv"
mkdir "$w/large"
python3 -B "$prior/tree.py" --inputs "$w/large" fib-{27,47,92,93,94,100,125,129} {mix,move,reverse}-86 grow-{6,7,11,12} equal-{64,90,128} mix-240 move-240 rise-116 reverse-126
bash "$v/2026-12-29-word-counts/link.sh" "$d/check.rs" "$w/wider-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/large/"*.yu
```
