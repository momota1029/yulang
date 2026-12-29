# 同じ列の反復位置に書き込む機械語

[計画](plan.md)。[状態のある整数範囲](../2026-12-29-indexed-loops/README.md)で
正常終了する全経路が同じ列に、現在の反復変数の位置で 1 回書く場合を対象にした。
停止する分岐は書き込まない。書き込みを省く正常経路、別の列や別の添字があり得る場合は従来どおり。
計画を作るときに各出口を見る。呼び出しのたびに生きている列の長さを読み、開始位置から末尾までと
残り件数の小さい方を上限とする。負の開始では 0 件。遅延した整数列は
[最初の確定](../2026-12-29-initial-column/README.md)後の新しい位置で計算する。
先に読んだ列や始点、ポインタを次の呼び出しで使わない。

[Prefix.lean](Prefix.lean) で、上限未満の位置が有効、短くなった場合の次の位置が無効、
途中の停止と組み合わせても確定できる長さが同じであることを確認した。
`--trust=0` で `CommonStore.stopped` は `propext` と `Quot.sound`、
`bounded` と `exact` は加えて `Classical.choice` に依存。
機械語が定めた位置だけに書くことは証明の範囲外。
1 回の呼び出しで上限計算は O(1)、反復は O(n) のまま。読み出しや演算の失敗は元の位置で処理する。

## 結果

[入力と集計](writes.py)。WSL2、Core i7-12700、CPU 8、Rust 1.100.1、
release、`syntax,pdf,jit`。入力を用意し `say 0` と `say 1` の間で、
配列の準備、必要な機械語生成と計算を測った。全件の表示と期待結果の照合はその後。
ABBA と BAAB 各 8 組を混ぜる前に 2 組予熱。組内の 2 回の平均の中央値を ms で示す。
[範囲検査だけをまとめる](prefix.txt)案、[分岐後の書き込みもまとめる](shared.txt)案を
それぞれ同一の変更前バイナリと測った。[直接比較](paired.txt)も行った。
各結果に範囲、短縮した組数、連続 4 組を単位に再抽出した変化率の中央 95% がある。元データは同名の CSV。

| 入力 | 件数 | 変更前 → 両方をまとめた版 | 変化 | 範囲検査だけをまとめた版との直接比較 |
| --- | ---: | ---: | ---: | ---: |
| 範囲から逆順に読む | 32,768 | 0.364 → 0.318 | −12.54% | −11.98% |
| 同上 | 131,072 | 0.531 → 0.498 | −6.22% | −0.99% |
| 同上 | 262,144 | 0.813 → 0.781 | −3.99% | −4.84% |
| 具体化した列から逆順に読む | 131,072 | 0.583 → 0.546 | −6.28% | −4.31% |
| 添字列と範囲 | 65,536 | 0.320 → 0.281 | −12.03% | −12.52% |
| 両分岐で書き込む | 131,072 | 0.601 → 0.581 | −3.37% | +0.50% |
| 片方で書き込む | 131,072 | 0.571 → 0.545 | −4.62% | +2.18% |
| 安定整列、同値多数 | 65,536 | 6.840 → 5.724 | −16.32% | −14.18% |
| 安定整列、散在 | 65,536 | 8.246 → 7.634 | −7.43% | −7.62% |

整列の下 2 行は変更前との比較と直接比較でともに 16/16 組短縮した。
複数の出口から書き込む値と更新後のスカラーを合流させ、1 か所で書き込む案を採用した。
直接比較で単純な分岐と長い逆順読み出しの差は判別できない。
[変更前](shared-before-counters.txt)、[範囲検査だけ](prefix-after-counters.txt)、
[採用版](shared-after-counters.txt)の件数は同一。[計時](meter.tsv)は 75 起動、78.43 秒。

## メモリと再開

Valgrind Memcheck で [両分岐](both.yu)、[書かない経路](some.yu)、
下記の 5 入力を観測用プログラムで確認した。3 版ともエラー 0、
確定・間接リーク 0、`possibly lost` は 350 ブロック 36,047 バイト。
[失敗時の出力](aborts.rs)を観測なしで調べた変更前と採用版もエラー 0、
確定・間接リーク 0、`possibly lost` は 329 ブロック 34,817 バイト。
CLI では `--help` だけでも両版で 1 件、main より前の mimalloc 初期化
`_mi_os_init` から `_mi_strnlen` の未初期化値の警告がある。
上記の検査はシステムアロケータで行った。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-common-loop-writes
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
cp -a "$w/store" "$w/separate"
python3 -B "$d/separate.py" "$w/separate"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" shared separate store
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(range-{32768,65536,131072,262144} packed-{32768,131072} mixed-65536 branch-131072 skip-131072 order-{ties,scattered,late}-65536)
mkdir "$w/inputs"
python3 -B "$d/writes.py" --inputs "$w/inputs" "${args[@]}"
mem=(valgrind --tool=memcheck --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61)
for t in shared separate store; do
    root=$w/$t-jit
    bash "$v/2026-12-29-stable-order/counters.sh" "$w/$t-counter" "$root" "$w/inputs/"*.yu
    "${mem[@]}" "$w/$t-counter" "$d"/{both,some}.yu "$w/inputs/"{range-32768,packed-131072,branch-131072,skip-131072,order-late-65536}.yu
    if [[ $t != separate ]]; then
        dirs=()
        for p in "$root"/build/*/*/out "$root/deps"; do
            if [[ -d $p ]]; then dirs+=(-L "dependency=$p"); fi
        done
        rustc --edition 2024 -O "$d/aborts.rs" "${dirs[@]}" --extern "yu_core=$root/libyu_core.rlib" -o "$w/$t-aborts"
        "${mem[@]}" "$w/$t-aborts"
        valgrind --tool=memcheck --track-origins=yes "$root/yuami" --help
    fi
done
compare_writes() {
    local file=$1 left=$2 right=$3
    taskset -c 6-8 nice -n10 python3 -B "$d/writes.py" "$w/$left-jit" "$w/$right-jit" "${args[@]}" > "$w/$file.csv"
    python3 -B "$d/writes.py" "$w/$file.csv"
}
compare_writes prefix shared separate
compare_writes shared shared store
compare_writes paired separate store
```
