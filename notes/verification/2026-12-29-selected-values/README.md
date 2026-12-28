# 行番号と型の異なる値を集める

[計画](plan.md)の対象は `(0..<n).fold [] take` で条件を満たす行の値だけをリストに追加する処理。
[数値で行を選ぶ試験](../2026-12-29-selected-rows/README.md)で見つけた時間差を、
同じ入力と条件で [追加する要素だけを変えて](pair.py)調べた。

```yu
my take a i = if xs[i] > 750.0: a+[xs[i]] else: a
```

## 原因と変更

行を選ぶ計画の出力は、追加する値と追加の可否の 2 項からなる。
[合流地点の観測](joins.txt)で、`a+[i]` は整数型のまま変換できる一方、
`a+[xs[i]]` のときは実数の `Column(0)` と整数の `Item` が合わず、
一括処理を断念していたことを確認した。後者の整数は `a` をそのまま返す腕で
[選択計画](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/real/lower/traversal.rs)
が用いる仮の値である。

`7cf8ae8246` の [演算の型を決める処理](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/lanes/lower.rs)
で、選択の最終出力から分岐の末尾にある対応する 2 個のコピーをたどる。
一方の可否が定数の偽と確定するとき、他方の値だけを引き継ぐ。
可否自体は元の条件から決まる。分岐の途中で使われる値、両方とも追加し得る場合、
通常のタプルの畳み込みには従来の型検査を用いる。両腕の演算、検査、呼び出し数の照合は
合流時の処理より先に行う。検査できない場合の逐次実行も残した。
各分岐での判定は定数時間。入力に対する作業量は引き続き O(n) で、1 行ずつの
コールバック実行を避け、事前検査した列の読み出しと条件付きの書き込みに移る。

[Absent.lean](Absent.lean) で、未選択の値を異なる型に置き、選択された値を
`Option` で観測するときの等式を示した。左右両方の向きと通常の合流、同じ観測値を
追加する列での等しさを扱う。`lean/` から
`lake env lean --trust=0 -DwarningAsError=true ../notes/verification/2026-12-29-selected-values/Absent.lean`
を実行。`MaskedJoin.absent_left`、`absent_right`、`join` は公理を使わず、
`selected` は `Quot.sound` を使う。計画への変換やメモリの操作との対応はこの証明の対象外。

## 変更前後

[前の実験](../2026-12-29-selected-rows/README.md)の採用版を両方に使い、`7cf8ae8246` を適用した。
Core i7-12700、WSL2 Ubuntu 26.04.1、Rust 1.100.1、`--release --features syntax,pdf`、
mimalloc、JIT 無効、CPU 8 固定。0 から始まる行番号 i に対して
`x = 0.25*((7919*i) mod 16381)-1024` の規則で 20 万行を作り、
`x > 750` を満たす 113,350 行を集める。入れ子の例はさらに `x < 2100` を課す。
出力の配列を作るところまでを計時し、入力列の準備、コンパイル、起動、
出力の印字と照合を除く。測定中は各回で件数と 5 か所の値を確認。
別途 [全件](all.sh)で変更前後と Python が独立に作った結果を照合し、
[7 種、6,012,873 B](full.txt) がバイト単位で一致した。

[対比較](columns.py)では [前回と同じ集計器](../2026-12-29-column-scans/balance.py)で
各版を ABBA または BAAB の順で各 2 回実行して 1 組とした。
予熱 2 組を除く [各 128 組](join.csv)を 64 組ずつ両順に割り付けた。
各組の平均時間の中央値と、連続 4 組を単位に 5,000 回復元抽出した区間を示す。

| 追加内容 | 基準 → 変更後 (ms) | 変化率 | 95% 区間 (%) | 短縮した組 / 128 |
| --- | ---: | ---: | ---: | ---: |
| 行番号（対照） | 0.187 → 0.189 | +1.07% | −1.32〜+3.35 | 57 |
| 値 | 38.526 → 0.282 | −99.27% | −99.29〜−99.25 | 128 |
| 条件を逆にした値 | 41.316 → 0.270 | −99.35% | −99.36〜−99.32 | 128 |
| 既存の 2 要素に続けて値を追加 | 38.418 → 0.268 | −99.30% | −99.32〜−99.27 | 128 |
| 0.25 倍した値 | 39.742 → 0.400 | −98.99% | −99.01〜−98.97 | 128 |
| 入れ子の条件 | 39.866 → 0.389 | −99.02% | −99.05〜−99.00 | 128 |
| 比較で得た真偽値 | 39.570 → 0.378 | −99.04% | −99.06〜−99.03 | 128 |

Callgrind 3.26.0 の [同じ区間の命令数](ir.tsv)は対照が 2,699,968 → 2,700,079、
値が 517,980,023 → 3,100,277、入れ子が 525,543,562 → 7,042,403。各 1 回、予熱なし。
時間の大幅な短縮はこれまで一括処理に入れなかった形での結果である。

## 別処理系との同時計測

[測定器](other/versus.py)で用意済みの同じ 20 万行から値の配列を作った。
単一の CPU 8 に固定。各実装を起動して予熱し、他の処理を待たせて 1 つずつ実行した。
8 通りの各実装が各測定順を 1 回ずつ取るように最初の並びをずらす。
最初の 8 回を除いた [各 64 回](versus.csv) の中央値と四分位範囲（ms）を示す。
計時の後で各実装とも 113,350 個と先頭 3 個、中央と最後の値を検査した。
Yuami 内の上の対比較とは別の回である。

| 実装 | 中央値 | 中央の 50% | 配列の構築 |
| --- | ---: | ---: | --- |
| Yuami | 0.4092 | 0.3782–0.4532 | `fold` と条件付きのリスト追加 |
| NumPy 2.3.5（Python 3.14.4） | 0.7893 | 0.7024–0.9875 | `x[x > 750.0]` |
| [R 4.5.2](other/select.R) | 0.9986 | 0.8135–1.7111 | `x[x > 750]` |
| [V8 14.6（Node 26.14.0）](other/select.js) | 6.3395 | 5.0468–8.5416 | `Float64Array.filter` |
| 同、ループ | 0.9843 | 0.7503–1.4039 | 事前確保して先頭部分の `subarray` を返す |
| [OCaml 4.14.2](other/select.ml) | 0.6684 | 0.4720–1.0513 | `ocamlopt -O3`、実数配列と採用件数 |
| [Rust 1.100.1](other/select.rs) | 0.3030 | 0.2810–0.3786 | `-O`、`Vec::with_capacity` と `extend` |
| [C（GCC 15.2.0）](other/select.c) | 0.2333 | 0.2034–0.2949 | `-O3`、`malloc` と採用件数 |

結果を入れる領域の確保は含めた。C は配列全体の初期化を省いて候補を書いてから
位置を進める。Rust は採用時にだけ追加する。OCaml は入力長の実数配列をゼロで初期化する。
未使用容量、解放や GC のタイミング、各時計の精度には違いがある。
この 1 条件では NumPy や R のマスク添字より短く、Rust と C のループより長かった。
位置の偏り、行数、値の種類、実装の書き方で大小関係が変わり得る。

## 再現

[ソースの組み立て](versions.sh)は [列の走査](../2026-12-29-column-scans/README.md)
および [数値での選択](../2026-12-29-selected-rows/README.md) と共通。
復元した両版の `lib`、yu-core のソース、ビルド関連、テスト、計測用スクリプトを
実験時と照合した。起点は `98b8c068ee`。本流への載せ直しに伴うコミット ID の更新後も
比較対象に使った Rust 差分は一致する。実行には上の各言語と Valgrind のヘッダが必要。

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
d=$v/2026-12-29-selected-values
c=$v/2026-12-29-column-scans
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" typed join
a=$w/typed-rlib b=$w/join-rlib
bash "$d/all.sh" "$d" "$a/yuami" "$b/yuami"
cd "$w/typed"
unset MIMALLOC_ALLOW_THP MIMALLOC_PURGE_DELAY
nice -n 9 taskset -c 6-8 python3 -B "$d/columns.py" "$a" "$b" >"$w/join.csv"
nice -n 9 taskset -c 6-8 python3 -B "$d/other/versus.py" "$b" >"$w/versus.csv"
for lib in "$a" "$b"; do
    mkdir "$lib-ir"
    python3 -B "$d/pair.py" "$lib-ir"
    nice -n 13 taskset -c 6,7 bash "$c/ir.sh" "$lib" "$lib-ir" value index nested
done
```

記録の集計には
ルートで `python3 -B "$d/columns.py" "$d/join.csv"` と
`python3 -B "$d/other/versus.py" "$d/versus.csv"` を使う。
[選択前後の観測](joins.txt)には `stream` の別の複製で
[列処理の計画の表示](../2026-12-29-selected-rows/trace.py) と
[合流の表示](trace.py) を順に適用した。開発ビルドの `yuami` で
`pair.py` が出力した 7 本を実行し、`PLAN`、`JOIN` と選択の `LANES` を取り出した。
計時用の実行ファイルには両方とも含めていない。

[計時記録](meter.tsv)は計画の表示 7 起動、対比較 15 起動、処理系の比較 8 起動、
命令数の比較 6 起動で 36 起動、113.16 秒（拡大枠 120 起動、40 分）。

## 実装の確認

本流 `fc562a708d` に載せた段階で、`syntax,pdf` の関連テスト 3,692 件が成功し、
15 件が ignored。別に `math_pdf` は ignored を含む 263 件、`syntax,pdf,jit` は
列処理 43 件、`cps_runtime` 495 件、`script_rows` 1,144 件が成功した。
整形、依存グラフ、ワークスペースの check、既定機能なしの check、Playground の
Wasm 向け check も通した。いずれも Rust の変換全体の形式的な証明を与えるものではない。

その後 `ad24ad3759` に載せ直し、Rust の差分が同一であることを照合した。
整形、依存グラフ、ワークスペースの check と `syntax,pdf` の列処理 34 件、
`cps_runtime` 495 件、`script_rows` 1,146 件を再確認した。
