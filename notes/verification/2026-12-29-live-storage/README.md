# 初期化式の管理表を共有する二案の比較

[計画](plan.md)。二案とも本体への採用を見送った。コンパイル中に要求する
バイト数は減ったが、ピークは下がらず、処理時間の差も小さかった。
基準は[配列の比較](../2026-12-29-indexed-gather/versions.sh)で使った `joint`。
`before` と呼ぶ。実験用の差分はそれぞれ基準に適用する。

- [hold](hold.patch) は命令列を解決した後、各本体に未確定の入口を置き、
  特殊化で入口だけを置き換える。
- [phase](phase.patch) は命令列と解決結果を同じ表に置き、戻り値の検査に
  必要な情報だけを残して入口つきの表に移す。

[InitializerTable.project](Entries.lean) は順番を保って入口だけを埋める操作を扱う。
`lake env lean --trust=0 -DwarningAsError=true` で `propext` と `Quot.sound` への
依存を確認した。両案の Rust 実装や差分コンパイル全体を対象とする証明は行っていない。

## 観測

[確保の集計](../2026-12-27-inference-storage/count.rs)はコンパイル開始を基準に測る。
要求量の累計、同時に生きている要求の最大増分、完了時の増分をバイトで示す。
プロセス全体の常駐メモリとは異なる。命令数は Callgrind で別に測定した。

| 入力 | 版 | 累計 | 最大増分 | 完了時 | Ir |
|---|---|---:|---:|---:|---:|
| 格子路 | [before](before-paths.alloc) | 265,599,369 | 62,290,963 | 37,568,709 | 1,389,368,167 |
| | [hold](hold-paths.alloc) | 262,698,307 | 64,225,027 | 37,568,709 | — |
| | [phase](phase-paths.alloc) | 260,763,652 | 62,290,963 | 37,568,709 | 1,388,100,847 |
| 図版 | [before](before-graphics.alloc) | 247,707,975 | 57,517,533 | 32,285,113 | 1,307,066,680 |
| | [hold](hold-graphics.alloc) | 245,217,043 | 59,178,493 | 32,285,113 | — |
| | [phase](phase-graphics.alloc) | 243,556,241 | 57,517,533 | 32,285,113 | 1,305,856,055 |

`hold` はピークが増えた段階で採用候補から外した。`phase` との時間比較では
[正順](times-0.jsonl)と[逆順](times-1.jsonl)を各 1 組予熱、24 組計時。
コンパイルで返す情報と VM の全出力（格子路 21,312、図版 62,101 バイト）を照合した。
CPU 8。区間は連続 2 組単位で再標本化した中央 95%。

| 入力 | 処理 | before → phase 中央値 (ms) | 短縮 | 変化の区間 (%) |
|---|---|---:|---:|---:|
| 格子路 | コンパイル | 340.974 → 334.480 | 23/48 | −14.26 ～ +6.68 |
| 図版 | コンパイル | 360.654 → 341.569 | 25/48 | −11.02 ～ +6.77 |
| 格子路 | VM | 17.667 → 17.834 | 20/48 | −6.53 ～ +7.89 |
| 図版 | VM | 9.756 → 9.805 | 27/48 | −7.22 ～ +12.22 |

いずれの区間も差なしを含む。コンパイルの Ir の減少は約 0.09%。
格子路の要求累計は約 4.84 MB 減ったが、保持量は両方の入力で同じだった。
保存イメージや差分検査の全体比較には進んでいない。

## 再現

[計時枠](meter.tsv)は予備の確保元調査 6 起動を含め 34 起動、150.90 秒。
以下は表の本測定。WSL2、Core i7-12700、Rust 1.100.1、Valgrind 3.26.0。
`latinmodern-math.otf` を収めたディレクトリを使う。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-live-storage
w=$(bash "$v/2026-12-29-indexed-gather/versions.sh" "$(mktemp -d)/work")
for t in hold phase; do
  cp -a "$w/joint" "$w/$t"
  git -C "$w/$t" apply --no-index < "$d/$t.patch"
done
bash "$v/2026-12-29-column-scans/build.sh" "$w" joint hold phase
mkdir "$w/pair"
for t in before hold phase; do
  lib=${t/before/joint}
  bash "$d/workers.sh" "$w/joint" "$w/pair" "$t" "$w/$lib-rlib"
done
bash "$d/measure.sh" "$w/joint" "$w/pair" "$(kpsewhich latinmodern-math.otf)"
grep '^totals:' "$w/pair/"*.cg
PYTHONPATH="$v/2026-12-29-yumark-total" python3 -B - "$w/pair" <<'PY'
from joint import pooled
from pathlib import Path
import sys
pooled(Path(sys.argv[1]))
PY
```
