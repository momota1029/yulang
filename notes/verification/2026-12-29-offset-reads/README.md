# 逆順・隣接行・不規則な添字の列走査

[判断基準](plan.md)に基づき、[型を指定した処理の比較版](../2026-12-29-argument-casts/README.md)
の `finish` から各変更を順に適用した。構築や表示を含まない時間と、要素ごとの出力検査を分けた。

## 適用条件

1. `align`（`32adbbc8d6`）は、列の入力ごとにどの添字の値を読むかを持つ。
   同じ列を同じ位置で使うときは共有する。添字が異なるときだけ、既存の入力数上限内で
   読み出しを追加する。`i+c`、`c+i`、`i-c`、`c-i` の形を対象とし、定数部分は
   その呼び出しの整数値と検査付き加減算で求める。計算結果は次の呼び出しに持ち越さない。
2. `only`（`4f71af3636`）は、全行の添字が有効と分かってから、他の読み手のない
   添字計算だけを省く。通常の出力、条件、合流、ほかの計算が使うものは残す。
   式の位置の集合は既存の 64 スロットに対応する。ずれた添字がなければ逆向きの検査はしない。
3. `zero`（`1dbe2e4921`）は、不規則な添字でずれが 0 のとき、
   外側で一度判定して従来の直接読み出しを使う。

連続した行では、正方向はスライスを借り、逆方向は検査した部分を逆順に複製する。
明示した行番号の列は連続性を全件確認できなければ各行の位置を検査する。
先頭を取り除いた列のずれは、元からある論理ビューを通じて扱う。
追加の領域は既存のセル数上限に含める。範囲外、桁あふれ、累積値によって変わる添字など、
事前検査が失敗する場合は未確定の処理を取り消す。これにより、分岐で読まない位置での
失敗を避け、実際に失敗する場合の位置とメッセージを保つ。

[Indices.lean](Indices.lean) は連続列の平行移動、逆順、逆順の範囲、
2 列読み出しが成功した場合の更新の順序、確認済みの検査だけの除去を扱う。
`--trust=0`、警告のエラー化、`#print axioms` で検査。
`checked_only` は `propext`、`forward`、`backward`、`paired` は `propext` と
`Quot.sound`、`bounds` はこれらと `Classical.choice` に依存する。
Rust でのスロットの認識や実装全体との対応は未証明。

## 比較条件

[入力生成と計測](windows.py)は 20 万行。`xs[i] = (i % 1021) × 0.25 − 112`、
`n = 200000`、`ids[i] = (131071 × i) % n`。
[計測器](../2026-12-29-column-scans/balance.py)でコンパイル済みのプログラムと
準備済みの入力を使い、各呼び出しで列を新しく作るか集計値を求める。
出力検査と入力の作成は区間の外。Rust 1.100.1、`syntax,pdf` の release、
WSL2、Core i7-12700、CPU 8、キャッシュ無効。別のビルドが同時に動く環境。
比較ごとに 2 組の予熱後、ABBA と BAAB を同数ずつ混ぜた。
各組の各版の 2 回の平均を取り、その中央値の比を比べる。
区間は 4 組ずつを単位に組を崩さず 5,000 回再標本化した中央 95%。
機械や負荷を変えた推定には用いない。

- [初回 16 組](first.txt)（[記録](first.csv)）で整列だけの影響を調べた。
- [追加 128 組](extra.txt)（[記録](extra.csv)）で `align` と `only` を比べた。
  逆順は 0.496 → 0.202 ms、隣接差分は 0.378 → 0.150 ms、各 128/128 組で短縮した。
- [変更前と only の 64 組](combined.txt)（[記録](combined.csv)）で、
  `ids.map: \i -> xs[i]` が +15.95%、区間 [−1.69, +30.01]%。
  [対照 256 組](controls.txt)（[記録](controls.csv)）では +8.30%、区間 [+5.85, +13.58]%。
  [命令数](ir.tsv)が 3,408,159 → 3,808,242 に増えていたため、`zero` を追加した。

## 最終比較

`finish` と `zero` の [64 組](final.txt)（[記録](final.csv)）。
命令数は別の実行で、Valgrind 3.26.0 の Callgrind により区間を切り出した。

| プログラム・出力 | 中央値 ms 前 → 後 | 変化 | 短縮した組 | 命令数 前 → 後 |
| --- | ---: | ---: | ---: | ---: |
| `xs[i]` | 0.186 → 0.189 | +1.61% | 33/64 | — |
| `xs[i+3]` | 30.938 → 0.163 | −99.47% | 64/64 | 330,613,163 → 186,719 |
| `xs[n-1-i]` | 34.543 → 0.217 | −99.37% | 64/64 | 368,213,472 → 1,209,905 |
| `xs[i+1]-xs[i]` | 40.884 → 0.197 | −99.52% | 64/64 | 440,615,244 → 338,101 |
| `xs[i]-xs[n-1-i]` | 45.019 → 0.506 | −98.88% | 64/64 | — |
| `xs[ids[i]]` | 0.974 → 0.950 | −2.50% | 32/64 | 3,408,159 → 3,408,236 |
| `xs[n+2-ids[i]]` | 55.798 → 1.120 | −97.99% | 64/64 | — |
| `xs[i] > -10` なら `xs[n-1-i]` を残す | 60.343 → 0.521 | −99.14% | 64/64 | 612,500,516 → 2,220,471 |
| `s + xs[i+1] - xs[i-1]` の `fold` | 47.843 → 2.633 | −94.50% | 64/64 | 517,004,014 → 30,293,049 |
| 同式をトップレベルの `for` で計算 | 52.680 → 53.714 | +1.96% | 24/64 | — |

[対照 256 組](final-control.txt)（[記録](final-control.csv)）で
`xs[ids[i]]` は 0.672 → 0.682 ms、+1.50% [−2.50, +8.07]%。
`xs[i]` は 0.178 → 0.184 ms、+3.23% [−1.42, +6.89]%。
どちらもこの条件で差を識別できない。末尾の `for` は書き込み先の制約で一括処理に入らなかった。
[2 演算の順序](../2026-12-29-ordered-steps/README.md)と
[参照の位置](../2026-12-29-loop-references/README.md)を別途調べた。

[全件の出力とハッシュ](outputs.txt)は 10 ケース合計 10,568,292 バイト。
[全件照合](full.sh)で 4 版とも Python で作った期待値と一致した。
直線の位置、逆順、分岐ごとの異なるずれ、型付きの元のリスト、同じ値を条件や結果にも使う例、
途中の合計に応じた添字、範囲外、途中で止まる処理を検査した。
`i+shift` の `shift` が条件で 0 と 1 に変わる例は、生成命令を調べると
二つの読み出しに分かれ、それぞれの位置を検査した後で条件に従って選んでいた。
元の所有権テストには同じ位置を剰余で計算する例を用い、個別処理の期待を残した。
単純な逆順で両側の分岐をまとめるテストも加えた。

## 再現

[復元手順](versions.sh)の 3 版を実験時のソース・標準ライブラリ・計測器と照合した。
前段の `finish` と同じく、後から統合した入れ子処理の修正は計時に含めない。
[起動記録](meter.tsv)は 116 起動、合計 346.27 秒。
下記の `check` は比較する版、組数、記録名、任意の対象を受け取る。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
c=$v/2026-12-29-column-scans
d=$v/2026-12-29-offset-reads
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" finish align only zero
cd "$w/finish"
bash "$d/full.sh" "$d" "$w/"{finish,align,only,zero}"-rlib/yuami"
check() {
    local a=$1 b=$2 n=$3 name=$4
    shift 4
    nice -n9 taskset -c 6-8 python3 -B "$d/windows.py" "$n" "$w/$a-rlib" "$w/$b-rlib" "$@" >"$w/$name.csv"
    python3 -B "$d/windows.py" "$n" "$w/$name.csv"
}
check finish align 16 first
check align only 128 extra direct shift reverse difference ends identity scattered selection neighbors
check finish only 64 combined
check finish only 256 controls identity direct
check finish zero 256 final-control identity direct
check finish zero 64 final
cases=(shift reverse difference selection neighbors identity)
for t in finish align only zero; do
    mkdir "$w/$t-ir"
    python3 -B "$d/windows.py" --inputs "$w/$t-ir" 200000 "${cases[@]}"
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" "${cases[@]}"
done
python3 -B "$d/counts.py" "$w/"{finish,align,only,zero}"-ir"
```
