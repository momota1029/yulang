# 第 1 引数を list float とした選択

[対象と条件](plan.md)。`564b487984` では、選択に使う最上位の関数に
第 1 引数のリスト変換が 1 個だけある場合、要素型を既存の検査に引き渡す。
`bind` で受けた `prefix_base` と、各変換、出力の要素、前から保持する値を照合する。
単純な数値の型に限る。リストの中身を参照する式、通常の呼び出しに現れる
リスト引数、別の表現への変換には同じ省略を適用しない。
[Selected.lean](Selected.lean) は、有効な入力で変換が恒等的で、成功する
各行の処理がその条件を保つときの再検査の省略を示す。`--trust=0`、警告の
エラー化と `#print axioms` で検査。公理は `propext`。VM での前提の充足は
この補題の範囲外。

## 入力と観測

[生成器](pick.py)で 20 万個の値を用意し、1 から 199,999 までを走査する。
`column[i]>100` のときに `column[i]` または `column[199999-i]` を末尾に追加する。
最初の 1 要素を含む場合、初期値が空の場合、全件、該当なしを含む。
[全出力](full.txt) 8 例、計 11,566,949 バイトが両版と Python の期待値で一致した。
別途 1,031 個の値で [cells](baseline-observe.txt) と [accept](accept-observe.txt)
を調べた。`list float` で `reduced` は 0 → 1,030、同じ構造の整数、真偽値、
注釈なしでは既に 1,030。

## 準備した列から結果の確定まで

CPU 8、予熱 2 組、本測定 ABBA・BAAB 各 16 組。実時間の単位は ms。
各回の照合には長さと 3 要素を使った。

| 対象 | 中央値 前 → 後 | 変化 | 短縮した組 | Callgrind 命令数 前 → 後 |
| --- | ---: | ---: | ---: | ---: |
| 順方向 | 150.290 → 0.402 | −99.73% | 32/32 | 1,139,547,127 → 1,022,367 |
| 逆方向 | 151.299 → 0.811 | −99.46% | 32/32 | 1,174,947,325 → 2,227,789 |
| 空から逆方向 | 147.341 → 0.707 | −99.52% | 32/32 | 未計測 |
| 全行を追加 | 133.223 → 1.040 | −99.22% | 32/32 | 未計測 |
| 該当なし | 74.790 → 0.800 | −98.93% | 32/32 | 未計測 |
| 整数 | 0.614 → 0.655 | +6.76% | 9/32 | 2,224,490 → 2,224,494 |
| 真偽値 | 0.619 → 0.587 | −5.09% | 20/32 | 4,222,993 → 4,222,997 |
| 注釈なし | 0.549 → 0.476 | −13.25% | 18/32 | 2,224,369 → 2,224,366 |

[生データ](accept.csv)、[範囲と再標本化](accept.txt)、[命令数](ir.tsv)。
整数、真偽値は変化の区間に 0% を含む。注釈なしは区間が負だが、命令数の変化が
ほぼなく、短縮したのも 18 組なので経路の高速化とは結論しない。

[従来の入力](../2026-12-29-prefix-types/typed.py)では列の生成も含め、
予熱 1 組と交互 3 組で比較した。[生データ](typed.csv)、[カウンタ](typed.txt)、
[集計](history.txt)。末尾への連結は 5,000 行で 3.1565 → 0.3114 ms、
1 万行で 6.9242 → 0.5085 ms。先頭への追加・展開、分数の例は改善を確認できない。
[計時記録](meter.tsv)は計 42 起動、141.11 秒。`baseline` は `cells` を指す。

## 再現

[比較条件](../2026-12-29-offset-reads/README.md)と共通の CPU、Valgrind のヘッダ、
ビルド済みの Lean ライブラリ、Git の履歴が必要。計時用のソースを
[versions.sh](versions.sh) で復元する。テスト、文書、並行した他の変更は加えない。
```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-typed-selection
c=$v/2026-12-29-column-scans
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" cells accept
cd "$w/finish"
mkdir "$w/inputs"
python3 -B "$d/pick.py" --inputs "$w/inputs" 1031
bash "$d/full.sh" "$d" "$w/"{cells,accept}"-rlib/yuami"
nice -n9 taskset -c 6-8 python3 -B "$d/pick.py" 32 "$w/cells-rlib" "$w/accept-rlib" > "$w/accept.csv"
python3 -B "$d/pick.py" 32 "$w/accept.csv"
p=$v/2026-12-29-prefix-types/typed.py
nice -n9 taskset -c 6-8 python3 -B "$p" "$w/cells-rlib" "$w/accept-rlib" > "$w/typed.csv"
python3 -B "$p" "$w/typed.csv"
for t in cells accept; do
    bash "$v/2026-12-29-loop-references/observe.sh" "$w/observe" "$w/$t-rlib" "$w/inputs/"*.yu
    mkdir "$w/$t-ir"
    python3 -B "$d/pick.py" --inputs "$w/$t-ir" 200000 reverse plain direct int bit
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" reverse plain direct int bit
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{cells,accept}"-ir"
```
