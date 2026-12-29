# 遅延した整数範囲から直接読み込む

[計画](plan.md)。[最初の書き込み](../2026-12-29-initial-column/README.md)を
処理しても、別の列が読み取り専用の範囲のときは機械語に移れなかった。
整数を読む命令に限り、実行時の表に長さ、配列の先頭アドレス、範囲の開始値を渡す。
添字は符号なしで同じ列の長さと比較する。配列はその要素をロードし、範囲は
開始値に添字を足す。範囲を表す null に対するロードは発行しない。

`Column::bind` は毎回、空でなければ最後の値まで 64 ビット符号付き整数で表現できる
ことを確認する。範囲の長さは最大 2⁶³、負の添字は長さの検査で失敗する。
書き込み先の範囲は従来どおり、最初に書き込みが成功するまで配列にしない。
呼び出し間で実データ、開始値、長さ、アドレスを持ち越さない。
1 回の読み出しは O(1)、追加の表は最大 4 列。全要素を並べた一時配列は作らない。

[Read.lean](Read.lean) の `RangeInput.indexed` は展開した列と計算による
添字参照が一致すること、`fits` は両端が表現できるとき内部の値も範囲内にあることを示す。
`--trust=0` で確認。前者は `propext`、後者は `propext`、`Classical.choice`、
`Quot.sound` に依存。Rust の参照や生成した機械語の正しさは範囲外。

## 定常時と切り替えの比較

[版の復元](versions.sh)、[入力と照合](reading.py)。WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、release、`syntax,pdf,jit`。入力を作った後、出力の表示・全件照合の前まで。
関数内での出力配列の初期化、必要なら機械語の生成も含む。
予熱 2 組、ABBA と BAAB を 8 組ずつ混ぜた 16 組。組内 2 回の平均の中央値、単位は ms。
[全標本](dynamic.csv)、[範囲と対の差](dynamic.txt)。

| 処理 | 件数 | 前 | 後 | 変化 | 短縮した組 |
|---|---:|---:|---:|---:|---:|
| 範囲の逆順読み出し | 8,192 | 0.098 | 0.099 | +0.85% | 6/16 |
| 同上 | 32,768 | 0.602 | 0.385 | −36.14% | 16/16 |
| 同上 | 65,536 | 0.898 | 0.457 | −49.08% | 16/16 |
| 同上 | 131,072 | 1.527 | 0.628 | −58.86% | 16/16 |
| 配列の逆順読み出し | 131,072 | 0.633 | 0.656 | +3.61% | 7/16 |
| 添字配列から範囲を読む | 65,536 | 0.625 | 0.354 | −43.40% | 16/16 |
| 整列、同順位多数 | 65,536 | 11.144 | 9.384 | −15.80% | 15/16 |
| 整列、分散 | 65,536 | 14.359 | 12.263 | −14.60% | 15/16 |
| 整列、降順 | 65,536 | 7.633 | 6.190 | −18.91% | 14/16 |
| 整列、末尾で逆転 | 65,536 | 3.555 | 3.770 | +6.04% | 8/16 |

一律に表現を判定する費用を調べるため、最初に配列だけを使えば元のロードを発行し、
初めて読み取り専用の範囲が必要なときに再生成する[試作](slices.py)と比べた。
[変更前との比較](adaptive.csv)と[集計](adaptive.txt)。
[一律から再生成への比較](paired.csv)と[集計](paired.txt)。
131,072 件の配列の逆順は 0.719 → 0.718 ms（9/16 組短縮）。
同じ関数に配列と範囲をこの順で渡すと 1.124 → 1.465 ms（0/16 組短縮）。
切り替えを含めた差が大きく、一律に扱う版を選んだ。

[変更前との再計測](repeat.csv)と[集計](repeat.txt)。
同じ関数に配列、範囲の順で渡す例は 1.985 → 0.999 ms。
配列だけの例は 0.721 → 0.799 ms。初回の変化率の再抽出範囲は
+0.11% ～ +6.55%、再計測は −7.62% ～ +14.27%。
既に配列のときは小さな悪化の可能性が残る。末尾で逆転する例の差も不確定。
計算量は同じで、長い範囲で命令の解釈を省ける。[計時](meter.tsv)は 68 起動、120.52 秒。

## 正しさとメモリ

[範囲が先](read.yu)と[配列が先](switch.yu)で、異なる長さ、両端の 64 ビット整数、
書き込み前のスナップショットを確認した。[変更前](old-counters.txt)、
[採用版](dynamic-counters.txt)、[再生成版](adaptive-counters.txt)の計数は計時と別。
範囲が先のとき、機械語が処理した件数は 32,768 → 131,069、途中停止は 0 件。
`cps_runtime local_loops::` の 34 件で、列の末尾を越える添字、負の添字の診断も確認した。
3 版で Valgrind 3.26 の [Memcheck](memcheck.txt) を実行し、いずれもエラー 0、
確定・間接リークは 0。リークの可能性はすべて 501 ブロック、51,113 バイト残った。
この検査は実行した経路に限られる。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-native-read-ranges
s=$v/2026-12-29-stable-order
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
cp -a "$w/dynamic" "$w/adaptive"
python3 -B "$d/slices.py" "$w/adaptive"
rustfmt --edition 2024 "$w/adaptive/crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/stateful/native.rs"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" current dynamic adaptive
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(range-8192 range-32768 range-65536 range-131072 packed-131072 mixed-65536 order-{ties,scattered,down,late}-65536)
mkdir "$w/inputs"
python3 -B "$d/reading.py" --inputs "$w/inputs" "${args[@]}" switch-131072
for t in current dynamic adaptive; do
    bash "$s/counters.sh" "$w/$t-counter" "$w/$t-jit" "$d/read.yu" "$d/switch.yu" "$w/inputs/"*.yu
    valgrind --tool=memcheck --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 \
      "$w/$t-counter" "$d/read.yu" "$d/switch.yu" "$w/inputs/"{range-32768,packed-131072,mixed-65536}.yu
done
compare_readers() {
    local file=$1 left=$2 right=$3
    shift 3
    taskset -c 6-8 nice -n9 python3 -B "$d/reading.py" "$w/$left-jit" "$w/$right-jit" "$@" > "$w/$file.csv"
    python3 -B "$d/reading.py" "$w/$file.csv"
}
compare_readers dynamic current dynamic "${args[@]}"
compare_readers adaptive current adaptive "${args[@]}" switch-131072
compare_readers paired dynamic adaptive packed-131072 switch-131072 range-131072 mixed-65536 order-{ties,scattered,down}-65536
compare_readers repeat current dynamic packed-131072 range-131072 switch-131072 order-late-65536
```
