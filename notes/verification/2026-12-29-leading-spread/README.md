# 後続要素のあるリスト展開

[調査条件](plan.md)。`72c97cc892` は、リスト式のうち最後の展開を探す。
同じ式の別の項目にも、後続命令にも必要ないことを確かめた束縛か、
この式のためだけの一時変数だけを移動対象とする。さらに実行時に、共有されていない
平坦な列であり、継続を運ぶ値でないことを確かめてから、格納領域と所有者を使い回す。
式は既に評価済み。先頭の読み飛ばし分を除き、後続の値を右から読み、
この部分だけを元の順序に戻す。先行する要素と展開は従来どおり先頭に加える。
複数回の読み出し、元のリストの別名、効果、パターンでの分割、範囲もテストした。

[Spread.lean](Spread.lean) の `LastSpread.assemble` と `keepTail` が扱うのは
要素の並び。`--trust=0`、警告のエラー化、`#print axioms` で検査し、公理は `propext`。
Rust の生存解析と参照数の判定を含む証明は範囲外。

## 2,000 行の畳み込み

用意した `0..<2000` のうち 11 の倍数以外で更新する。
[通常の式](spread.py)と、条件で[毎回長さを読む式](read.py)を分けた。
後者は列全体をまとめて扱う経路に乗らない。CPU 8、ABBA・BAAB を均等にし、
予熱 2 組を除外。各組で同じ版の 2 回を平均してから中央値を比較した。

| 式 | [比較元](../2026-12-29-prepend-selection/README.md) (ms) | 所有者も再利用 (ms) | 短縮した組 |
| --- | ---: | ---: | ---: |
| `[i,..a,i+1]` | 66.469 | 0.565 | 24/24 |
| `[..a,i,i+1,i+2]` | 104.215 | 0.676 | 24/24 |
| `[..a,(i,i+1)]` | 34.706 | 0.690 | 24/24 |
| 長さを読む `[..a,i]` | 34.262 | 0.648 | 32/32 |
| 長さを読む型付きの `[..a,i+0.5]` | 79.287 | 0.939 | 32/32 |
| 長さを読む `a+[i]` | 0.759 | 0.767 | 12/32 |

通常の単一要素の追加は既に短い。[通常](carry.txt)と[長さを読む場合](carry-read.txt)の
全結果に、連続 4 組を単位とする 5,000 回の再抽出の中央 95% を併記した。
[格納領域だけを再利用する案](reuse.patch)の[通常](reuse.txt)と[長さを読む場合](reuse-read.txt)も比較。
[両案の直接比較](owners.txt)では、所有者も保持することで `[..a,i]` が
0.660 → 0.550 ms（−16.79%、93/96 組）、`[i,..a]` が 0.710 → 0.622 ms
（−12.49%、89/96 組）。`a+[i]` は +0.56% [−5.69, +6.89]%。

[通常 8 ケース](carry-full.txt) 126,195 バイトと[長さを読む 5 ケース](carry-read-full.txt)
53,197 バイトを Python の期待値と全文照合。[経路](carry-observe.txt)と
[長さのある経路](carry-read-observe.txt)は別に 1,234 行で確認。
[命令数](ir.tsv)は 1,250 行で、両側への追加が 278,644,118 → 3,055,542、
長さを読む型付きの末尾追加が 255,392,780 → 5,162,183。
共通の命令数ドライバに `pairs` という統計用の入力名があるため、この名前の
3 測定は対象外。入力ファイルを点検して `tuples` で取り直した組の追加は
139,917,043 → 3,309,301。時間用ドライバは独自の入力を生成する。
[計時](meter.tsv)は対象外の 3 件を含む 100 起動、合計 326.89 秒。

## 再現

[測定環境](../2026-12-29-offset-reads/README.md)で、`ends` を `baseline` として扱う。
`versions.sh` は `1dbe2e4921` を含まない測定時のソースを復元する。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-leading-spread
r=$v/2026-12-29-column-scans
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
bash "$r/build.sh" "$w" ends reuse carry
ln -s "$w/ends-rlib" "$w/baseline-rlib"
cd "$w/finish"
export YUAMI_CACHE=off YULANG_CACHE=off
for t in reuse carry; do
    for x in '' read-; do
        bash "$d/${x}full.sh" "$d" "$w/ends-rlib/yuami" "$w/$t-rlib/yuami" | cmp - "$d/carry-${x}full.txt"
    done
    nice -n9 taskset -c 6-8 python3 -B "$d/spread.py" 24 "$w/ends-rlib" "$w/$t-rlib" > "$w/$t.csv"
    python3 -B "$d/spread.py" 24 "$w/$t.csv"
    nice -n9 taskset -c 6-8 python3 -B "$d/read.py" 32 "$w/ends-rlib" "$w/$t-rlib" > "$w/$t-read.csv"
    python3 -B "$d/read.py" 32 "$w/$t-read.csv"
done
nice -n9 taskset -c 6-8 python3 -B "$d/read.py" 96 "$w/reuse-rlib" "$w/carry-rlib" > "$w/owners.csv"
python3 -B "$d/read.py" 96 "$w/owners.csv"
for x in spread read; do
    dir="$w/$x-inputs"
    mkdir "$dir"
    python3 -B "$d/$x.py" --inputs "$dir" 1234
    for t in baseline reuse carry; do
        lib="$w/$t-rlib"
        bash "$v/2026-12-29-loop-references/observe.sh" "$w/$t-obs" "$lib" "$dir/"*.yu
        dst="$w/$t-read-ir"
        cases=(last typed first plus)
        if [[ $x == spread ]]; then
            dst="$w/$t-ir"
            cases+=(both tuples)
        fi
        mkdir "$dst"
        python3 -B "$d/$x.py" --inputs "$dst" 1250
        if [[ $x == spread ]]; then
            for ext in yu out; do mv "$dst/pairs.$ext" "$dst/tuples.$ext"; done
        fi
        nice -n11 taskset -c 11-12 bash "$r/ir.sh" "$lib" "$dst" "${cases[@]}"
    done
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{baseline,reuse,carry}{,-read}-ir
```
