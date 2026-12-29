# 整数の負号を小さいオペランドに保持する

[長い二分岐の検査](../2026-12-30-recursive-window/README.md)で
`flat` と `product` が 4 秒で打ち切りになった。負の境界値と
負の定数を返す葉の両方が、`-1` を掛ける命令に変換されていた。
そのため通常の整数リテラルと同じ形の二分岐として扱えなかった。

`Tree::Negate` のコンパイルで子が `Src::Small` となり、
符号を変えた結果も収まる場合だけ直接の整数オペランドを返す。
処理は負号ごとに一定。浮動小数点、`i32::MIN` の反転などは従来の処理を使う。
[Literal.lean](Literal.lean) の `negative` と `exact` が扱うのは整数の恒等式と範囲。
`--trust=0`、警告エラー化で確認した。公理は `propext`、
`Classical.choice`、`Quot.sound`。式の型付けや命令変換は別の検査となる。

[24 件の生成器](../2026-12-30-recursive-window/cases.py)による全出力が
整数の全項を保持する別計算と一致した。`flat` は 0.03 秒、`product` は
0.02 秒で完了。これは各 1 回の起動を含む完了検査で、倍率の比較には使わない。
`-0.0`、広い負数、重ねた負号についても単体テストで通常と観測の双方を照合した。
[Memcheck](memory.txt) の無効なアクセスと確定・間接リークは 0 件。
`possibly lost` は 12,717 バイト。[台帳](meter.tsv) は 146 起動相当、17.36 秒。

## 元の入力を使った対照

[JIT 版二つと六つの比較対象](../2026-12-29-runtime-comparison/README.md)。
CPU 8 で順番を変えた 3 周、各 5 回の予熱と 10 回の本測定。全 1,800 件を照合。
値は計算部分の中央値 ms。[分布](compared/summary.csv)、[計時](compared/total.csv)。
`fib` は計算した部分問題を再利用するので、他言語の単純再帰とは実行する仕事量が異なる。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `tak` | 0.155 | 0.151 | 0.093 | 0.139 | 0.276 | 0.317 | 2.716 | 2.122 |
| `fib` | 0.001 | 0.001 | 0.651 | 1.230 | 2.842 | 2.349 | 26.817 | 21.007 |
| `mandel` | 0.275 | 0.272 | 0.204 | 0.453 | 0.207 | 0.224 | 9.652 | 9.980 |
| `queens` | 0.265 | 0.238 | 0.140 | 0.207 | 0.393 | 0.626 | 4.125 | 8.955 |
| `collatz` | 0.700 | 0.645 | 0.348 | 0.701 | 0.758 | 0.995 | 14.944 | 11.310 |

## 再現

`EXAMPLES` には比較用プログラムの絶対パスを設定する。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-negated-literals
base=$v/2026-12-30-recursive-window
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && lake env lean --trust=0 -DwarningAsError=true "$d/Literal.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" rolling minus
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
python3 -B "$base/cases.py" "$w/cases"
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-30-wide-rows/check.rs" "$w/minus-jit" "$w/check"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
cd "$w/current"
for p in "$w/cases/"*.yu; do
    "$w/minus-jit/yuami" run --depth 65536 "$p" > "$p.got"
    cmp "${p%.yu}.out" "$p.got"
done
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/cases/"*.yu
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" tak fib mandel queens collatz --run "$w/languages" "$w/rolling-jit/yuami" "$w/minus-jit/yuami"
```
