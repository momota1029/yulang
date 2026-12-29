# 長い再帰で必要な範囲だけを保持する

[計画](plan.md)に沿って、[128 段までの実装](../2026-12-30-wide-rows/README.md)と比較した。
二つの子の移動量の最大公約数を刻み、終端から逆に値を計算する。
深さは元の短い移動量から計算し、刻み幅を理由に余分な深さを要求しない。
常に葉に届く側は表の幅に含めない。使わない引数の結合に失敗した場合も試行を中止できる。

長い側の試行は 65,536 箇所まで。有限の列に対する循環バッファは最大 4,096 枠、
加減算は 64 ビットに高さを加えた値、乗算は 4,096 ビットを上限として、
幅との積を 16,777,216 ビット以下に制限した。これは数値の大きさに関する制限であり、
アロケータを含むメモリの実測値とは異なる。
元の整数の表現域は変えていない。検査が通らない場合は本来の処理へ戻る。

[Window.lean](Window.lean)の `separate`、`slide`、`child`、`completed` は
[等間隔の列](../2026-12-30-integer-subproblems/IntegerSubproblems.lean)を読むための
範囲と剰余による格納位置を扱う。`--trust=0`、警告のエラー化、`#print axioms` で
`propext` と `Quot.sound` を確認した。Rust のビット演算、上限の導出や
命令列を認識する過程はこの検査の対象外。

## 検査と時間

短い枝は [36 種類の 16 組](jit.txt)と[その記録](jit.csv)で照合した。
`fib 129` は約 0.008 ms のまま。全表で独立に計算した [24 件](cases.py)では
22 件が一致し、[Memcheck](memory.txt) で無効なアクセス、確定・間接リークは 0。
`possibly lost` 12,717 バイトを含む。残る `flat` と `product` は負の整数を
条件または葉に持ち、通常の木の走査に戻って 4 秒の制限に達した。
手前に定数の乗算が出ていることを命令列から確認した。
[台帳](meter.tsv)は失敗と再実行を含む 171 起動相当、約 57 秒。

[処理系間の比較](table.md)では二項を保持する反復を [Rust](linear.rs)、
[Node](linear.js)、[Python](compare.py) に書いた。Rust は Yuami と同じ
`num_bigint` の `BigInt` を使う。Yuami は二分岐のソース。
各開始位置から 15 個の連続する項を求め、各周で先頭 5 個を予熱に使う。
CPU 8 で処理系の順を毎周変え、3 周とも全桁を高速ダブリングの答えと照合した。
[生データ](times.csv)の計時は文字列化、出力、検算を含まない。
全 900 個の答えが一致した。単位は ms。

| 開始位置 | Yuami | Rust | Node | Python |
| ---: | ---: | ---: | ---: | ---: |
| 130 | 0.00525 | 0.00160 | 0.00392 | 0.00257 |
| 1,000 | 0.06251 | 0.01052 | 0.05831 | 0.03451 |
| 4,096 | 0.31977 | 0.07100 | 0.24285 | 0.20516 |
| 16,000 | 2.59182 | 0.88621 | 2.12343 | 2.31792 |
| 60,000 | 22.96284 | 14.07591 | 29.18760 | 34.18195 |

## 再現

`EXAMPLES` は元の入力を置いた絶対パスを指定する。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-recursive-window
prev=$v/2026-12-30-integer-subproblems
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && lake env lean --trust=0 -DwarningAsError=true -R "$prev" -o "$w/IntegerSubproblems.olean" "$prev/IntegerSubproblems.lean" &&
  LEAN_PATH="$w" lake env lean --trust=0 -DwarningAsError=true "$d/Window.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" wider rolling
bash "$d/build.sh" "$w/rolling-jit" "$w/comparison"
ulimit -s 65536
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
cd "$w/current"
keys=(fib-{2,6,12,18,27,30,47,92,93,100,120,129} equal-{6,12,18,128} {rise,mix,move,reverse}-{8,18,28,86} grow-{4,6,7,10})
taskset -c 6-8 python3 -B "$prev/tree.py" "$w/wider-jit" "$w/rolling-jit" "${keys[@]}" > "$w/jit.csv"
python3 -B "$prev/tree.py" "$w/jit.csv"
taskset -c 8 python3 -B "$d/compare.py" "$w/comparison" "$w/rolling-jit/yuami" 130 1000 4096 16000 60000
python3 -B "$d/cases.py" "$w/cases"
bash "$v/2026-12-29-word-counts/link.sh" "$v/2026-12-30-wide-rows/check.rs" "$w/rolling-jit" "$w/check"
files=()
for p in "$w/cases/"*.yu; do
    case "$p" in
        */flat.yu|*/product.yu) timeout 4 "$w/check" "$p" || test "$?" -eq 124 ;;
        *) files+=("$p") ;;
    esac
done
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "${files[@]}"
```
