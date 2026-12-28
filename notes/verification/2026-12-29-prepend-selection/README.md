# リストの先頭への追加と展開を伴う選択

[前段の型付きの例](../2026-12-29-typed-selection/README.md)は、先頭に追加する関数を
行ごとに呼んでいた。[調査の範囲](plan.md)。`7f33e43e95` で `[x]+a`、
`[x,..a]`、`[..a,x]` のうち、元のリストを調べず一方の端にだけ 1 個追加する
選択を認識する。先頭に追加する場合は初期値の私有コピーを反転してから各行を処理し、
最後にもう一度全体を反転する。入力行、ガード、添字検査の順序は同じ。
両側への追加が混ざる場合、長さを読む場合は従来の個別実行を使う。
[Front.lean](Front.lean) の `reversed` と `preserve` は、既に選択結果の決まった行の
列について、初期値も含む最終的な順序を示す。`--trust=0`、警告のエラー化と
`#print axioms` で検査し、公理は `propext`。コンパイラが条件を満たすこと全体の証明は含まない。

## 全件照合と経路

[入力](pick.py)は 3 要素の初期値または空リストに、`i>200` の行で
`column[i]` などを追加する。`back` は 20 万行の旧版で `timeout 130` に到達した。
この 1 例は行数を 2,500 に下げて両版を照合・計時した。他の 7 例は 20 万行。
[計 10,098,416 バイト](full.txt)が Python の結果と一致。`back` の 20 万行は
[変更後の全文](back-large.txt) 1,776,619 バイトを Python と照合した。
時間切れを計時結果に含めない。

計時とは別に 1,250 行で [accept](baseline-observe.txt) と [ends](ends-observe.txt) の
実行経路を調べた。`reduced` は `append` が 1,250 のまま、他は 0 → 1,250。
`copied_items` は `front` で 1,049 → 0、`back` では両方 0。
このカウンタは二項演算でのコピーを数え、リスト式で既存の要素を読み直す回数を含まない。

## 準備した列からの走査と出力作成

CPU 8、予熱 2 組、本測定 ABBA・BAAB 各 16 組。時間は ms。
各回の長さと 3 要素を照合した。

| 追加方法 | 中央値 前 → 後 | 短縮した組 | Callgrind 命令数 前 → 後 |
| --- | ---: | ---: | ---: |
| `[x]+a` | 119.520 → 0.748 | 32/32 | 1,059,254,987 → 7,545,628 |
| `[x,..a]` | 115.087 → 0.674 | 32/32 | 1,015,845,962 → 7,545,779 |
| `[..a,x]`（2,500 行） | 103.507 → 0.027 | 32/32 | 1,050,057,205 → 105,976 |
| `a+[x]` | 0.520 → 0.527 | 18/32 | 7,145,912 → 7,145,969 |
| 空から先頭へ | 108.144 → 0.735 | 32/32 | 未計測 |
| 該当なし | 69.892 → 0.473 | 32/32 | 未計測 |
| 逆向きに読んで先頭へ | 108.552 → 0.985 | 32/32 | 1,094,630,541 → 8,750,151 |
| 真偽値を先頭へ | 84.690 → 0.702 | 32/32 | 875,665,032 → 7,541,742 |

[生データ](ends.csv)、[範囲と再標本化](ends.txt)、[命令数](ir.tsv)。
`a+[x]` は再標本化の区間が −13.48% から +9.96% で差を確定できない。

以前の [型付きの入力](../2026-12-29-prefix-types/typed.py)も [予熱 1 組、交互 3 組](typed.csv)
で比較した。[集計](history.txt)では入力生成を含む 5,000 行の先頭への追加が
2.3835 → 0.2088 ms、展開が 2.1782 → 0.1881 ms。
[経路](typed.txt)は各例とも `grouped` が 0 → 4,999。対象外の分数の先頭追加は
2.6762 → 4.0261 ms と悪化した。3 組の範囲が重なったため、
[同じ 5,000 行を交互に 64 組](control.py) 測り直した。
[集計](control-report.txt)で分数の先頭追加は 4.8431 → 4.9625 ms、末尾は
5.1313 → 5.1185 ms。元の大きな差は再現せず、小さな差の有無は未確定。
同時に測った浮動小数点数の先頭追加は 4.6354 → 0.2959 ms、展開は
4.3468 → 0.2769 ms。[生データ](control.csv)、[カウンタ](control.txt)。
[計時記録](meter.tsv)は 55 起動、165.34 秒。`baseline` は `accept` を指す。

## 再現

[比較条件](../2026-12-29-offset-reads/README.md)と共通の CPU、Valgrind のヘッダ、
ビルド済みの Lean ライブラリ、Git の履歴が必要。計時用のソースを
[versions.sh](versions.sh) で復元する。テスト、文書、並行した他の変更は加えない。
```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-prepend-selection
c=$v/2026-12-29-column-scans
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" accept ends
cd "$w/finish"
mkdir "$w/inputs"
python3 -B "$d/pick.py" --inputs "$w/inputs" 1250
bash "$d/full.sh" "$d" "$w/"{accept,ends}"-rlib/yuami"
nice -n9 taskset -c 6-8 python3 -B "$d/pick.py" 32 "$w/accept-rlib" "$w/ends-rlib" > "$w/ends.csv"
python3 -B "$d/pick.py" 32 "$w/ends.csv"
p=$v/2026-12-29-prefix-types/typed.py
nice -n9 taskset -c 6-8 python3 -B "$p" "$w/accept-rlib" "$w/ends-rlib" > "$w/typed.csv"
python3 -B "$p" "$w/typed.csv"
nice -n9 taskset -c 6-8 python3 -B "$d/control.py" "$w/accept-rlib" "$w/ends-rlib" > "$w/control.csv"
python3 -B "$d/control.py" "$w/control.csv"
for t in accept ends; do
    bash "$v/2026-12-29-loop-references/observe.sh" "$w/observe" "$w/$t-rlib" "$w/inputs/"*.yu
    mkdir "$w/$t-ir"
    python3 -B "$d/pick.py" --inputs "$w/$t-ir" 200000 front spread back append offset bit
    python3 -B "$d/pick.py" --inputs "$w/$t-ir" 2500 back
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" front spread back append offset bit
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{accept,ends}"-ir"
mkdir "$w/large"
python3 -B "$d/pick.py" --full "$w/large" 200000 back
YUAMI_CACHE=off YULANG_CACHE=off "$w/ends-rlib/yuami" "$w/large/back.yu" > "$w/large/actual"
cmp "$w/large/"{actual,back.out}
```

## 統合検査

[型付き引数](../2026-12-29-typed-selection/README.md)と合わせて `136e486304` 上で検査した。
`syntax,pdf,jit` で lanes 47 件、cps_runtime 517 件、script_rows 1,150 件が通った。
通常構成の対象集合 3,753 件成功、15 件 ignored。別に math_pdf 268 件、packed 5 件、
最小構成の union_image 10 件が通った。集合には重複がある。
原稿のテスト中に実行用のシェルが終了したため、進行中のプロセスの終了と記録で
3 集合 115 件の成功を確認し、以降の検査を再開した。
fmt、依存グラフ、workspace と最小構成、Playground とエディタの wasm32 check も通った。
一部構成で既存の `letter` の未使用警告が残る。全機能の組合せは未検査。
