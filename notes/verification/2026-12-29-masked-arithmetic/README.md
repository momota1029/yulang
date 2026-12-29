# 条件付きの更新で演算を決める回数

[計画](plan.md)に沿って [masked](../2026-12-29-conditional-counts/README.md)
と `eb0cb840d9` の変更を加えた版を比較した。型をブロックの反復前に読み、
更新の向きと演算の種類も列内の各行の反復前に決める。整数のオーバーフローは
選択されない行も含めて検査し、不成立なら汎用経路に戻る。実数は順番を変えず、
一度も更新しなかったときは初期値のビットを保ち、更新したときだけ最後に NaN を正規化する。

[Visible.lean](Visible.lean) の `MaskedResult.visible` は、演算前の正規化の有無が
演算後に正規化した値を変えないという仮定の下での更新列の同値性。
`--trust=0` で警告をエラーにして検査し、`#print axioms` は `propext` のみ。
各浮動小数点演算が仮定を満たすこと、Rust とモデルの対応の証明は含まない。
NaN のビットを含むテストを実行した。

## 準備した 20 万行

CPU 8、予熱 2 組、ABBA・BAAB を各 48 組。各組の同じ版 2 回の平均を取り、
その中央値を ms で示す。区間は連続 4 組を単位に 5,000 回再抽出した中央 95%。

| 計算 | 中央値の変化 (ms) | 短縮した組 | 変化率と再抽出区間 |
| --- | ---: | ---: | ---: |
| 条件を満たす行番号の合計 | 0.789 → 0.274 | 95/96 | −65.25% [−66.69, −64.44] |
| 正の値を加算 | 0.952 → 0.509 | 96/96 | −46.53% [−47.57, −45.89] |
| 正の値を飛ばして減算 | 0.906 → 0.478 | 96/96 | −47.24% [−48.19, −46.59] |
| 負の値から累積値を減算 | 0.965 → 0.501 | 96/96 | −48.03% [−48.46, −46.83] |
| 条件を満たす行で乗算 | 1.094 → 0.655 | 96/96 | −40.06% [−41.31, −39.17] |
| 100 より大きい整数を加算 | 0.786 → 0.322 | 96/96 | −59.06% [−60.27, −57.76] |
| 条件ごとに実数 1.0 を加算 | 0.903 → 0.464 | 96/96 | −48.64% [−49.50, −47.71] |

[通常の比較](resolve.txt)と[演算を変えた比較](resolve-delta.txt)。
整数を一定量増やす専用経路では `mask` が −1.96% [−7.92, +3.39]、
`bits` が +8.52% [−0.75, +12.87] と区間が 0 を含む。
[前の命令数](../2026-12-29-conditional-counts/ir.tsv)と[変更後](ir.tsv)では
行番号の合計が 12,932,369 → 3,859,445、正の値の加算が 18,536,965 → 4,106,859。
[8 件](resolve-full.txt)と[6 件](resolve-delta-full.txt)の結果が一致。
[計時](meter.tsv)は再利用した比較元の命令数を除いて 44 起動、合計 69.33 秒。

## 再現

[元の環境](../2026-12-29-conditional-counts/README.md)を使う。
[各経路の記録](resolve-observe.txt)と[演算別](resolve-delta-observe.txt)には 1,031 行を使った。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-masked-arithmetic
p=$v/2026-12-29-conditional-counts
r=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$r/build.sh" "$w" masked resolve
cd "$w/finish"
export YUAMI_CACHE=off YULANG_CACHE=off
for x in counts delta; do
    group=""
    tasks=(mask down match false bits fold vary each)
    if [[ $x == delta ]]; then
        group=delta-
        tasks=(take skip right scale items grow)
    fi
    bash "$p/${group}full.sh" "$p" "$w/"{masked,resolve}"-rlib/yuami" | cmp - "$d/resolve-${group}full.txt"
    nice -n9 taskset -c 6-8 python3 -B "$p/$x.py" 96 "$w/masked-rlib" "$w/resolve-rlib" > "$w/$x.csv"
    python3 -B "$p/$x.py" 96 "$w/$x.csv"
    out="$w/resolve-${group}ir"
    mkdir "$out"
    python3 -B "$p/$x.py" --inputs "$out" 200000 "${tasks[@]}"
    nice -n11 taskset -c 11-12 bash "$r/ir.sh" "$w/resolve-rlib" "$out" "${tasks[@]}"
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/resolve-ir" "$w/resolve-delta-ir"
```
