# リストの連結結果でセルを丸ごと置き換える

[計画](plan.md)と[実装](../../../crates/yu-core/src/effect/nominal/syntax/script/cps/program/machine/state.rs)。
リスト同士の加算の次の命令が同じ結果をセル全体に書く場合に限り、両辺を評価した時点で
セルの現在位置を求める。参照自体と保存先が生きていることを確認し、上書きされる一時値と
旧セルの所有を解放した上で従来の連結を行う。結果のレジスタとセルの両方を更新する。
部分列、別名、再開のために保存されている値が残れば、参照数の検査によって共有を保つ。

[Append.lean](Append.lean) で上書き、公開された値、既存の観測値と接頭部の複製量を確認した。
`--trust=0` の公理依存は `retire` と `snapshots` が空、`view` と `count` が
`propext, Quot.sound`。参照の生存区間や Rust の割り当ては証明の対象外。
[実行テスト](../../../crates/yu-core/tests/cps_runtime/references.rs)で、
右辺で先にセルを書き換える場合、自己連結、別名、複数回の再開も照合する。

## 測定

[入力生成](append.py)は提供された 2 関数の最終的な長さの取得をリストの返却に置き換えた。
`fill` は連番を 1 個、`fill_state` は直前の状態から求めた値を 1 個ずつ追加する。
`front` は先頭への追加、`pair` は末尾に 2 個ずつ追加する対照。
表の数は反復回数。呼び出し区間を測り、表示後に全要素を Python の計算と照合した。

WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release `syntax,pdf` と
`syntax,pdf,jit`、キャッシュ無効。各入力を 2 組予熱し、ABBA、BAAB の順を交互に
同数ずつ採用した。表は組内の 2 回を平均した後の中央値と、短縮した組の数。
[通常版](plain.txt)と [JIT 版](jit.txt)は各 16 組。
8,192 回の[通常版](plain-mid.txt)と [JIT 版](jit-mid.txt)は各 8 組。
20,000 回の[通常版](plain-large.txt)と [JIT 版](jit-large.txt)は各 4 組。
再標本化は連続 4 組を単位に 5,000 回、中央 95% を示す。
4 組の測定では同じ標本しか取れず区間の幅は分からない。多重比較補正はしていない。

| 入力 | 通常版 (ms) | 変化 | 短縮 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `fill-64` | 0.060 → 0.023 | −61.14% | 16/16 | 0.045 → 0.016 | −63.53% | 16/16 |
| `fill-256` | 0.633 → 0.110 | −82.58% | 16/16 | 0.442 → 0.056 | −87.29% | 16/16 |
| `fill-1024` | 7.157 → 0.312 | −95.64% | 16/16 | 6.027 → 0.220 | −96.36% | 16/16 |
| `fill-4096` | 121.143 → 1.394 | −98.85% | 16/16 | 99.233 → 0.993 | −99.00% | 16/16 |
| `fill_state-64` | 0.088 → 0.041 | −53.55% | 16/16 | 0.065 → 0.033 | −50.23% | 16/16 |
| `fill_state-256` | 0.647 → 0.148 | −77.18% | 16/16 | 0.420 → 0.077 | −81.60% | 16/16 |
| `fill_state-1024` | 7.906 → 0.562 | −92.89% | 16/16 | 6.102 → 0.290 | −95.24% | 16/16 |
| `fill_state-4096` | 127.828 → 2.144 | −98.32% | 16/16 | 91.927 → 1.148 | −98.75% | 16/16 |
| `front-1024` | 9.293 → 0.376 | −95.95% | 16/16 | 6.023 → 0.222 | −96.31% | 16/16 |
| `pair-1024` | 17.055 → 0.485 | −97.16% | 16/16 | 11.872 → 0.276 | −97.68% | 16/16 |
| `fill-8192` | 439.594 → 2.552 | −99.42% | 8/8 | 344.568 → 1.541 | −99.55% | 8/8 |
| `fill_state-8192` | 479.506 → 4.011 | −99.16% | 8/8 | 341.406 → 2.213 | −99.35% | 8/8 |
| `fill-20000` | 2677.125 → 5.892 | −99.78% | 4/4 | 2310.538 → 4.433 | −99.81% | 4/4 |
| `fill_state-20000` | 2479.869 → 8.327 | −99.66% | 4/4 | 2131.557 → 5.754 | −99.73% | 4/4 |

`fill` と `fill_state` の 20,000 回では、[変更前](plain-before-counters.txt)の
199,990,000 個の既存要素の複製が [変更後](plain-after-counters.txt)に 0 個になった。
最初の 1 回を除き、どちらも 19,999 回、所有中の列を再利用した。
JIT 版の[前](jit-before-counters.txt)と[後](jit-after-counters.txt)でも同じ。
この数にはメモリ確保時の内部のコピーは含まない。
中央付近の分割や公開された古い値も含め、あらゆる連結が定数時間になるわけではない。

## 変更後の大きな入力

この表だけは[変更後の両実装](scaled.txt)を比較した。左が通常版で右が JIT 版。
反復数を 4 倍にすると時間はどちらの実装でもおよそ 4 倍になった。
末尾に 1 個ずつ追加する場合に既存の要素を繰り返し複製する傾向が解消している。

| 入力 | 通常版 → JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `fill-100000` | 29.979 → 28.858 | −3.74% | 11/16 |
| `fill-400000` | 133.456 → 129.513 | −2.95% | 10/16 |
| `fill_state-100000` | 44.686 → 48.601 | +8.76% | 6/16 |
| `fill_state-400000` | 192.052 → 190.348 | −0.89% | 7/16 |

## 対照

[JIT 版での他の入力](jit-pairs.txt)は準備後の実行全体を各 16 組。
[計測の合計](meter.tsv)は 90 起動、507.43 秒。ビルドと単体試験は含めない。

| 入力 | JIT 版 (ms) | 変化 | 短縮 |
| --- | ---: | ---: | ---: |
| `msort` | 50.760 → 48.879 | −3.71% | 9/16 |
| `exit` | 10.044 → 9.738 | −3.05% | 13/16 |
| `queens` | 12.894 → 12.491 | −3.13% | 7/16 |
| `trees` | 10.755 → 10.629 | −1.17% | 10/16 |
| `words` | 158.631 → 153.763 | −3.07% | 11/16 |
| `nondet` | 25.950 → 26.623 | +2.59% | 8/16 |
| `strings` | 13.643 → 13.324 | −2.34% | 8/16 |

## 再現

`EXAMPLES` に提供された比較用プログラムのディレクトリを絶対パスで指定する。
[共通スクリプト](../2026-12-29-word-counts/replay.sh)をリポジトリのルートから読む。

```bash
: "${EXAMPLES:?input directory}"
export EXAMPLES
source notes/verification/2026-12-29-word-counts/replay.sh
d=$v/2026-12-29-list-cell-append
yuami_build_versions "$d" "$(mktemp -d)/work" heads cell
driver="$d/append.py"
keys=({fill,fill_state}-{64,256,1024,4096} {front,pair}-1024)
python3 -B "$driver" --inputs "$w/inputs" "${keys[@]}"
python3 -B "$driver" --inputs "$w/inputs" {fill,fill_state}-8192 {fill,fill_state}-20000
for mode in jit rlib; do
    for t in heads cell; do
        yuami_count_inputs "$t-$mode"
    done
    yuami_compare_inputs "$driver" "$mode" "heads-$mode" "cell-$mode" 16 "${keys[@]}"
    yuami_compare_inputs "$driver" "$mode-mid" "heads-$mode" "cell-$mode" 8 {fill,fill_state}-8192
    yuami_compare_inputs "$driver" "$mode-large" "heads-$mode" "cell-$mode" 4 {fill,fill_state}-20000
done
yuami_compare_inputs "$driver" scaled cell-rlib cell-jit 16 {fill,fill_state}-{100000,400000}
yuami_compare_controls pairs heads-jit cell-jit msort exit queens trees words nondet strings
```
