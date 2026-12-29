# 2 回の適用が隣接する比較関数

[単語の集計](../2026-12-29-word-counts/README.md)から
[木の更新](../2026-12-29-avl-updates/README.md)までの変更を共通にした。
[計画](plan.md)に沿って、[引数の用意](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine.rs)
で、1 引数ずつの呼び出し 2 回が連続した場合を調べる。
[成立条件](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/comparison.rs)
は、評価済みの引数を元の位置から読めて、通常の非末尾呼び出しで中間の関数が
次の呼び出しだけに使われ、閉じた関数が元の 2 引数を比較して返すこと。
同じ種類の整数（64 ビットに収まるもの）、実数、文字列について、
従来と同じ比較演算と引数順を使う。順序の逆転も区別する。
遅延や消去、深さの課金、別の計算、効果、所有者を観測しうる値があれば見送る。
一つの比較を取り除くことも、文字列の順序を仮定することもない。

[Pair.lean](Pair.lean) で、中間値の保護が結果を変えないときの適用と、
成功時に等価な試行の棄却を扱った。`--trust=0` で両補題の公理依存は空。
比較を選ぶ検査と Rust の実装全体は証明の対象外。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/comparison/tests.rs)
は、同じ変数を 2 回読む、逆順に比較する、別の関数に渡す、環境を捕捉する、
引数を計算する、途中で 2 回再開する場合を含む。観測やデバッグは元の経路を使う。
[観測](jit-before-counters.txt)は 6 入力ですべて前後一致した。

## 辞書を更新する区間

WSL2、Core i7-12700 の CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`、
キャッシュ無効。比較の短縮は通常版と共通の処理だが、ここでの計時は JIT 版で行った。
[入力生成と照合](../2026-12-29-avl-updates/update.py)により、公開 API で更新し、
キーの生成と最終結果の列挙は計時外に置いた。最終的な全キーと件数を毎回照合。
`words` は最大 1,000 種類、`new` はすべて新規、`few` は最大 16 種類、`one` は同一キー。
2 組予熱後、ABBA と BAAB を各 8 組。組内は同じ版 2 回の平均とし、表にはその中央値を示す。
[集計](jit.txt)は連続 4 組ずつ 5,000 回再標本化した増減率の中央 95% と
短縮した組の数を含む。[生値](jit.csv)の単位は ns。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `words-375` | 11.058 → 5.663 | −48.79% | 16/16 |
| `words-3000` | 125.159 → 55.769 | −55.44% | 16/16 |
| `words-6000` | 255.634 → 112.537 | −55.98% | 16/16 |
| `new-3000` | 181.580 → 77.526 | −57.30% | 16/16 |
| `few-3000` | 46.079 → 22.134 | −51.96% | 16/16 |
| `one-3000` | 14.232 → 7.832 | −44.97% | 16/16 |

## 提供された呼び出し全体

[単語集計と 6 本の対照](jit-pairs.txt)（[生値](jit-pairs.csv)）では、
新しい機械を使う `words` 全体で 129.798 → 60.446 ms、短縮 16/16 組。
`nondet` が +5.50%（短縮 8/16、+0.95〜+9.65%）だったので、
全 7 入力の組数を 48 に増やして[再測定](repeat.txt)した（[生値](repeat.csv)）。
`words` は 128.746 → 60.810 ms（−52.77%、−56.09〜−51.26%）、
48/48 組で短縮した。`nondet` は 22.871 → 22.863 ms（−0.04%、
−2.16〜+1.07%）。残る対照 5 本も再測定では区間が 0 をまたいだ。
この対照から小さな影響一般を除外することはできない。

別途 [CLI で最初の 5 回を除く](../2026-12-29-word-counts/compare.py)と、
10 回 × 3 プロセスの中央値は [134.992 → 63.722 ms](jit-cli.txt)（−52.80%）。
表示を含み、入力のコンパイルや機械の準備は含まない。
[全 90 回](compare.csv)の答えを予熱時も確認した。
[計時記録](meter.tsv)は観測と再測定を含み 52 起動、159.01 秒。

## 再現

`EXAMPLES` には提供された比較用プログラムのディレクトリを絶対パスで指定する。

```bash
set -euo pipefail
: "${EXAMPLES:?input directory}"
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
v=$PWD/notes/verification
d=$v/2026-12-29-curried-comparison
base=$v/2026-12-29-word-counts
driver=$v/2026-12-29-avl-updates/update.py
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" cached pair
cd "$w/current"
ulimit -s 65536
keys=(words-{375,3000,6000} {new,few,one}-3000)
mkdir "$w/inputs"
python3 -B "$driver" --inputs public "$w/inputs" "${keys[@]}"
for t in cached pair; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/inputs/"*.yu > "$w/$t.txt"
done
cmp "$w/cached.txt" "$w/pair.txt"
bins=("$w/cached-jit" "$w/pair-jit")
taskset -c 6-8 python3 -B "$driver" "${bins[@]}" "${keys[@]}" > "$w/jit.csv"
python3 -B "$driver" "$w/jit.csv"
taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/cached-jit/yuami" "$w/pair-jit/yuami" words
for count in 16 48; do
    taskset -c 6-8 python3 -B "$base/pairs.py" --blocks "$count" "$EXAMPLES" "${bins[@]}" exit queens nondet trees fib tak words > "$w/$count.csv"
    python3 -B "$base/pairs.py" --blocks "$count" "$w/$count.csv"
done
```
