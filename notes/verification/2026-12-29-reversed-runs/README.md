# 降順で上昇が見つかった位置を使い直す

[計画](plan.md)。[降順の判定](../2026-12-29-descending-order/README.md)中、
上昇を初めて見つけた位置 r を残す。先頭と残りがどちらも狭義降順なら、
両端側の小さい順に添字を取り出し、一度のマージで安定な順序を得る。
同値なら小さい添字がある左列を先に取る。2 列目が 1 件でもこの経路を使える。
それ以外でも先頭が全体の半分以上を占める場合は、同値の元の順を守って先頭 r 件を反転し、
両方の作業列をその添字で初期化する。後ろの n−r 件は元の順で始め、
[各段で省ける組](../2026-12-29-sorted-prefix/README.md)だけ飛ばす。
比較と書き込みは前者が O(n)、後者が O(n + (n−r) log n)。
判定の入口で対象外なら従来の処理が残る。

[Turn.lean](Turn.lean) は初期列の先頭と後尾、先頭が置換なら全体も置換になること、
逆向きのマージでの残数と境界、同値時の添字の前後、終了時の消費数を扱う。
`--trust=0` で `permutation` は公理なし、`keepsTail` は `propext`、
残りは `propext` と `Quot.sound`、`finished` だけはさらに `Classical.choice` に依存。
比較の判定や全体の安定整列、実装との対応までは扱わない。

## 候補を選ぶ

[試作](turn.py)では有限性検査を外し、末尾から 8 件目で上がる 65,536 件に対し
[先頭を反転](seed.txt)で 4.255 → 3.449 ms、[逆向きにマージ](backward.txt)で
4.175 → 1.025 ms。[併用案](hybrid.txt)と逆向きだけを[直接比較](head.txt)すると、
先頭に同値がある場合は 4.251 → 3.195 ms、末尾に乱れがある場合は 4.359 → 3.356 ms。
どちらも 16/16 組が短く、末尾から 8 件目で上がる入力は差を判別できなかった。
併用案を採用し、長さを変数に取り出して公開関数で測り直した。

## 公開関数の計時

[共通手順](../2026-12-29-descending-order/runs.sh)。WSL2、Core i7-12700、CPU 8、
Rust 1.100.1、release、`syntax,pdf` に JIT 版だけ `jit` を追加。入力準備後の
`say 0` から `say 1` までに有限性検査、出力の準備、必要な機械語生成と `order` を含む。
表示と全添字の照合は計時外。2 組予熱後、ABBA と BAAB 各 8 組を混ぜ、
組内 2 回の平均の中央値を示す。[通常版](plain.txt)と [JIT 版](jit.txt)には範囲と
連続 4 組ずつ再抽出した変化率の中央 95% を併記した。元データは同名の CSV。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `order-inner-127` | 0.710 → 0.106 | −85.10% | 16/16 | 0.531 → 0.079 | −85.19% | 16/16 |
| `order-inner-8192` | 3.410 → 0.209 | −93.87% | 16/16 | 2.535 → 0.150 | −94.07% | 16/16 |
| `order-inner-65535` | 29.575 → 1.166 | −96.06% | 16/16 | 4.743 → 1.133 | −76.12% | 16/16 |
| `order-inner-65536` | 26.536 → 1.173 | −95.58% | 16/16 | 4.714 → 1.128 | −76.07% | 16/16 |
| `order-inner-65537` | 28.085 → 1.055 | −96.24% | 16/16 | 5.024 → 1.132 | −77.47% | 16/16 |
| `order-inner-131072` | 58.808 → 2.093 | −96.44% | 16/16 | 9.661 → 1.517 | −84.30% | 16/16 |
| `order-turn-65536` | 27.421 → 1.696 | −93.82% | 16/16 | 4.860 → 1.374 | −71.72% | 16/16 |
| `order-turnties-65536` | 27.907 → 6.470 | −76.81% | 16/16 | 5.535 → 4.030 | −27.19% | 16/16 |
| `order-rise-65536` | 26.750 → 1.147 | −95.71% | 16/16 | 5.160 → 1.369 | −73.46% | 16/16 |
| `order-noise-65536` | 29.605 → 5.581 | −81.15% | 16/16 | 5.822 → 3.980 | −31.64% | 15/16 |
| `order-short-65536` | 25.652 → 1.752 | −93.17% | 16/16 | 4.787 → 1.484 | −68.99% | 16/16 |
| `order-initial-65536` | 35.107 → 34.979 | −0.36% | 9/16 | 10.129 → 9.093 | −10.23% | 11/16 |
| `order-down-65536` | 0.378 → 0.374 | −0.85% | 6/16 | 0.961 → 0.910 | −5.23% | 11/16 |
| `order-blocks-65536` | 4.379 → 4.480 | +2.31% | 9/16 | 1.424 → 1.364 | −4.27% | 10/16 |
| `order-ties-65536` | 36.091 → 36.926 | +2.31% | 7/16 | 8.554 → 8.826 | +3.17% | 4/16 |
| `order-scattered-65536` | 35.889 → 36.510 | +1.73% | 7/16 | 10.632 → 10.729 | +0.91% | 9/16 |

末尾近くで上がる `inner` は 6 サイズ、両版とも全組で短縮した。65,536 件で
[通常版の前](plain-before-counters.txt)と[後](plain-after-counters.txt)、
[JIT 版の前](jit-before-counters.txt)と[後](jit-after-counters.txt)の
`local` はどちらも 1,048,576 → 65,541、`checked` は 131,062 のまま。
同値が散らばる `ties`、散在、降順と同値のある降順はどちらも再抽出区間に 0 が入る。
最初の逆転が早い `initial` では JIT 版だけが短縮を示した。

[境界入力](../2026-12-29-two-runs/boundaries.py)の全 92 プログラム、
4,240 列、266,124 要素で `order` と `rank` が両版とも参照結果に一致。
[計時](meter.tsv)は候補を含め 178 起動、127.28 秒。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-reversed-runs
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" shared tworuns turned
bash "$v/2026-12-29-column-scans/build.sh" "$w" tworuns turned
source "$v/2026-12-29-descending-order/runs.sh"
compiler=shared
driver=$d/turn.py
for variant in seed backward; do
    trial_order "$variant" tworuns before "$variant" order-inner-{127,8192,65535,65536,65537,131072} order-{turn,turnties,rise,noise,short,initial,down,blocks,ties,scattered}-65536
done
trial_order hybrid tworuns before hybrid order-{inner,turn,turnties,rise,noise,short,initial,down,blocks,ties,scattered}-65536
trial_order head tworuns backward hybrid order-{inner,turn,turnties,rise,noise,short,initial,down,blocks,ties,scattered}-65536
public_order tworuns turned order-inner-{127,8192,65535,65536,65537,131072} order-{turn,turnties,rise,noise,short,initial,down,blocks,ties,scattered}-65536
```
