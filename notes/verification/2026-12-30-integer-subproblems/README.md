# 一引数の純粋な再帰を小さな表で計算する

[最初の検討](plan.md)に沿い、[既存の分岐](../2026-12-29-remainder-tests/README.md)
と同じ版を比較元にした。[検出](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/direct/branch/native.rs)
の入口はコード中で一つの整数を境界と比較し、葉で整数定数か入力を返す関数。
枝で両方の引数が停止点へ向かう定数幅の移動であり、二つの再帰結果だけを使って
加算・減算・乗算する。関数名、例題の引数、答えを認識に使わない。

最長経路の辺数を `h` とし、深さの課金を先に調べる。等値で止まる場合は
両方の歩幅が等しく、停止点までの距離を割り切ることも要求する。
長い歩幅が短い歩幅の整数倍なら一本の等差数列を停止点から戻る。
そのほかの場合は、同じ段で右へ進んだ回数が同じなら引数も同じになる。
一段下の隣り合う値を読み、左から上書きして一行だけ残す。
時間はそれぞれ O(h)、O(h²)、表の上限は 129 語。適用範囲は 128 段まで。
途中の演算で範囲を超えた場合は表を捨て、通常の実行で続ける。

[IntegerSubproblems.lean](IntegerSubproblems.lean) の `line` と `layers` は
各表の関係式を満たしたとき、根の値を元の再帰規則で導けることを扱う。
`--trust=0` で検査した。`line` は `propext`、`Quot.sound` に、
`layers` はこの二つと `Classical.choice` に依存する。
Rust の認識、深さ、上書き操作の対応は未証明。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/direct/branch/native/rows.rs)
は歩幅を 1 から 5 まで動かし、増加と減少、停止点の通過、左右の違いと積の範囲を照合した。

## 入力を変えた比較

[生成](tree.py)で各例を作り、独立に求めた値と毎回照合した。
[観測の記録](jit-before-counters.txt)は 24 入力で前後が一致する。
観測では元の木をたどる。Memcheck は `fib-27` など 7 入力でエラー 0、確定リーク 0。
[各回](jit.csv)と[集計](jit.txt)では CPU 8 に固定し、新しい実行環境で前後を折り返す
16 組の中央値を比べた。単位は ms。

| 入力 | 変更前 | 変更後 | 短縮した組 |
| --- | ---: | ---: | ---: |
| `fib-2` | 0.001 | 0.001 | 5/16 |
| `fib-18` | 0.018 | 0.001 | 16/16 |
| `fib-27` | 1.295 | 0.017 | 16/16 |
| `fib-30` | 4.876 | 0.016 | 16/16 |
| 同じ引数を二度使う `equal-18` | 0.845 | 0.014 | 16/16 |
| 引数が増える `rise-28` | 0.273 | 0.005 | 16/16 |
| 歩幅が 2 と 3 の `mix-28` | 0.008 | 0.001 | 16/16 |

[対照](jit-pairs.txt)（[各回](jit-pairs.csv)）で `tak` は +0.21%、`collatz` は +2.40%。
同じ手順で小さな差まで安定して測れるとは限らない。
[計時の記録](meter.tsv)は 175 起動、164.06 秒。
`fib-92` は答えが一致し、`fib-93` は 4 秒で打ち切った。
答えが符号付き 64 ビットを超えて再帰をやり直す境界を見つけた。

## 元の例をほかの言語と比べる

[元の入力](../2026-12-29-runtime-comparison/README.md)に合わせ、プログラム内の時計を使う。
`fib` は表示を含む。3 周、各回 5 回の予熱の後、10 回ずつ測った中央値を ms で示す。
[各回](compared/total.csv)と[集計](compared/summary.csv)に加え、
[Yuami の前後だけを比べた記録](compare.csv)も残した。

| 入力 | 変更前 | 変更後 | C | OCaml | Node | LuaJIT | Python | Ruby |
| --- |  ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `fib` | 1.155 | 0.001 | 0.614 | 1.057 | 2.178 | 2.238 | 27.003 | 18.491 |
| `tak` | 0.101 | 0.142 | 0.086 | 0.105 | 0.245 | 0.318 | 1.908 | 1.618 |
| `collatz` | 0.560 | 0.578 | 0.296 | 0.640 | 0.616 | 0.837 | 14.526 | 10.930 |
| `mandel` | 0.230 | 0.332 | 0.200 | 0.345 | 0.209 | 0.211 | 8.757 | 8.805 |

`fib` では他言語側に二分岐の再帰を残している。計算量の差が時間の差に含まれる。
1 µs 前後の測定で表示や時計自体の影響も大きい。
`tak` と `mandel` はこの組では遅くなった。どちらも表を使える形の範囲外で、
コードの配置や実行時の負荷による影響を分離できていない。

## 再現

`EXAMPLES` は提供された比較用プログラムを含むディレクトリの絶対パス。

```bash
set -eu
: "${EXAMPLES:?input directory}"
v=$PWD/notes/verification
d=$v/2026-12-30-integer-subproblems
prior=$v/2026-12-29-branching-tails
base=$v/2026-12-29-word-counts
cross=$v/2026-12-29-runtime-comparison
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" test layer
export OCAMLOPT=$(opam var bin --switch=default)/ocamlopt
bash "$cross/prepare.sh" "$EXAMPLES" "$w/languages"
export EXAMPLES
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
keys=(fib-{2,6,12,18,24,27,30} equal-{6,12,18} {rise,mix,move,reverse}-{8,18,28} grow-{4,6})
mkdir "$w/inputs" "$w/compared"
python3 -B "$d/tree.py" --inputs "$w/inputs" "${keys[@]}"
for t in test layer; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/test.txt" "$w/layer.txt"
bins=("$w/test-jit" "$w/layer-jit")
taskset -c 8 python3 -B "$d/tree.py" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$d/tree.py" "$w/jit.csv"
taskset -c 8 python3 -B "$base/pairs.py" "$EXAMPLES" "${bins[@]}" tak collatz mandel queens trees > "$w/pairs.csv"
python3 -B "$base/pairs.py" "$w/pairs.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/test-jit/yuami" "$w/layer-jit/yuami" fib
taskset -c 8 python3 -B "$cross/compare_jit.py" "$w/compared" fib tak collatz mandel --run "$w/languages" "$w/test-jit/yuami" "$w/layer-jit/yuami"
bash "$base/link.sh" "$prior/check.rs" "$w/layer-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"{fib-27,rise-18,mix-18,equal-12,move-8,grow-6,reverse-8}.yu
```
