# 条件に合った行の個数と、変化する項の累積

[調査条件](plan.md)。比較の基準は [一方の端に追加する版](../2026-12-29-prepend-selection/README.md)
の `ends`。準備済みの 20 万行を 1 回走査し、最後の値を確定する。計算量は各版とも
行数に比例する。Rust の既定の移植可能な実行を対象にし、JIT のコード生成は変更しない。

## 2 つの変更

`a47c28e7f2`（`tally`）は、独立した条件を満たすたびに一定の整数を加減し、
それ以外の行では元の値を取る場合を調べる。条件には真偽値の列、または整数・実数の列と
定数・捕捉値の比較を使える。比較の左右を入れ替えるときは不等号の向きを変える。
否定は比較後に適用する。AVX2 のある x86_64 では長い数値列をその機能付きで集計する。

増分に全行数を掛け、その値を初期値に足すところまで `i64` に収まることを要求する。
途中で選ばない行の更新候補もこの範囲にある。計算できないとき、他のガードや
失敗し得る演算があるときは個々の処理を使う。[Count.lean](Count.lean) の `steps` は
真偽値の列を与えたときの整数の式、`within` は両端での検査から得る中間値の範囲を示す。

[最初の計時](tally.txt)では `mask` の中央値が 2.273 → 0.142 ms、96/96 組で短縮。
一方、正の値の位置を合計する `vary` は 2.164 → 2.386 ms（+10.29%）。
命令数は 26,006,120 → 26,006,243 であり、実時間の差をこの 123 命令で説明できない。
[初回のデータ](tally.csv)。

`da41bed1b8`（`masked`）は `tally` に加え、行ごとに項が変わる場合にも、
既にある列から演算の入力と選択のビットを読み、最後の 2 命令を行ごとに解釈する部分を省く。
左右の順序を固定し、各行の更新候補の演算を検査した後で結果を採用するか決める。
[Masked.lean](Masked.lean) は失敗を含む更新を行の連続するブロックで処理する場合の等式。
いずれも `--trust=0` と警告のエラー化、`#print axioms` で検査した。
`steps` と `blocks` は `propext`、`Quot.sound`、`within` はこれらと `Classical.choice`。
Rust の認識や機械語、型変換を含む全体の証明ではない。

## 実測

[共通条件](../2026-12-29-offset-reads/README.md)。CPU 8、予熱 2 組、本測定
ABBA と BAAB 各 48 組。時間は ms、`ends` → `masked`。
[入力](counts.py)は周期 1,021 の列。値と件数を Python の期待値と比較した。
[結果](masked-full.txt)、[時間](masked.csv)、[範囲と再標本化](masked.txt)、[命令数](ir.tsv)。

| 入力 | 中央値 前 → 後 | 短縮した組 | Callgrind 命令数 前 → 後 |
| --- | ---: | ---: | ---: |
| 正の実数の個数 | 2.052 → 0.111 | 96/96 | 26,006,601 → 149,044 |
| 11.5 より大きければ 3 を引く | 2.008 → 0.122 | 96/96 | 26,006,653 → 149,101 |
| 整数が 0 なら 7 を加える | 2.244 → 0.133 | 96/96 | 26,205,475 → 148,082 |
| 正でなければ加算 | 2.364 → 0.152 | 96/96 | 26,602,836 → 149,896 |
| 真偽値の列で加算 | 1.667 → 0.133 | 96/96 | 25,171,760 → 759,278 |
| `fold` の偽側で加算 | 1.876 → 0.114 | 96/96 | 25,363,121 → 206,976 |
| 条件に合う行の番号を足す | 2.017 → 1.132 | 96/96 | 26,006,120 → 12,932,369 |
| 全行で 1 を加える | 0.162 → 0.172 | 33/96 | 2,085,002 → 2,085,002 |

無条件の加算では変化の区間が −2.43% から +12.84% と 0% を含む。
[別の 6 例](delta.py)では正の実数の和が 2.243 → 1.533 ms、
左右を入れ替える減算が 1.870 → 1.286 ms、±1 の積が 2.579 → 1.794 ms。
[照合結果](masked-delta-full.txt)、[時間](masked-delta.csv)、[区間](masked-delta.txt)。
いずれも 1,031 行で別にカウンタを確認した。
[基本の例](masked-observe.txt)と[追加例](masked-delta-observe.txt)は両版で一致した。
[計時記録](meter.tsv)の合計は 83 起動、208.91 秒。`baseline` は `ends` を指す。

## 再現

[versions.sh](versions.sh) で各版のソースを復元する。
計時外のカウンタは[外側の参照の記録](../2026-12-29-loop-references/README.md)と同じ方法で、
入力生成時の行数を 1,031 に変えて取得する。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-conditional-counts
c=$v/2026-12-29-column-scans
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" ends tally masked
cd "$w/finish"
bash "$d/full.sh" "$d" "$w/"{ends,tally,masked}"-rlib/yuami"
bash "$d/delta-full.sh" "$d" "$w/"{ends,masked}"-rlib/yuami"
for t in tally masked; do
    taskset -c 6-8 python3 -B "$d/counts.py" 96 "$w/ends-rlib" "$w/$t-rlib" >"$w/$t.csv"
    python3 -B "$d/counts.py" 96 "$w/$t.csv"
done
taskset -c 6-8 python3 -B "$d/delta.py" 96 "$w/ends-rlib" "$w/masked-rlib" >"$w/masked-delta.csv"
python3 -B "$d/delta.py" 96 "$w/masked-delta.csv"
for t in ends tally masked; do
    mkdir "$w/$t-ir"
    python3 -B "$d/counts.py" --inputs "$w/$t-ir" 200000
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" mask down match false bits fold vary each
    if [[ $t != tally ]]; then
        mkdir "$w/$t-delta-ir"
        python3 -B "$d/delta.py" --inputs "$w/$t-delta-ir" 200000
        bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-delta-ir" take skip right scale items grow
    fi
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{ends,tally,masked,ends-delta,masked-delta}"-ir"
```
