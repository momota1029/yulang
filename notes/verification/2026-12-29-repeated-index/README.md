# 反復中の同じ添字を一度だけ読む

[計画](plan.md)に沿い、ローカルループの命令列を構築するとき、
同じ列の同じスロットを添字として読み出した直近 4 件を調べる。
手前で成功した読み出しと同じなら、その結果のスロットを返す。
分岐の子は共通部分だけを継承する。添字付きの書き込みを保留した後に読み出す計画は元から作らず、
各一時スロットには確定まで一度しか代入しない。コストは構築時に各参照で最大 4 件の比較で、
実行時には探索も追加メモリもなく、別の反復や呼び出しの中身は使わない。

[Lookup.lean](Lookup.lean) の `RepeatedIndex.unchanged`、`shared` は
列と添字が変わらず、先の読み出しが現在の経路上にある場合の同値性を扱う。
`--trust=0` で `propext` だけに依存。実装がその前提を保つことは別途確認した。
`cps_runtime local_loops::` に、36 回の読み出し、添字の代入、分岐ごとに異なる
有効範囲の例を追加した。

## 命令と時間

[直前のマージ](../2026-12-29-merge-cursors/README.md)からの差。
WSL2、Core i7-12700、CPU 8、Rust 1.100.1、release、`syntax,pdf`。
JIT では `jit` も有効。入力生成後の `say 0` から `say 1` までを測り、
出力初期化と必要な機械語生成を含めた。表示と全件照合は計時外。
ABBA と BAAB を混ぜた 16 組の前に 2 組を予熱。組内の各版 2 回の平均について中央値を ms で示す。
[通常版](plain.txt)と[JIT](jit.txt)に範囲、短縮した組数と連続 4 組を単位に再抽出した
変化率の中央 95% を収録。元の計時は同名の CSV。

| 1 要素での処理 | 件数 | 通常版 | 変化 | JIT | 変化 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 読み出し 1 回 | 65,536 | 0.364 → 0.355 | −2.47% | 0.750 → 0.760 | +1.35% |
| 同じ値を 4 回足す | 65,536 | 1.276 → 0.913 | −28.49% | 0.987 → 0.797 | −19.26% |
| 同じ値を 36 回足す | 8,192 | 14.512 → 0.754 | −94.81% | 17.846 → 1.034 | −94.21% |
| 逆順の要素と比較して選択 | 65,536 | 1.425 → 1.403 | −1.53% | 1.163 → 1.019 | −12.38% |
| 同順位多数の安定整列 | 65,536 | 43.718 → 40.821 | −6.63% | 14.043 → 12.467 | −11.23% |
| 値の散らばる列の安定整列 | 65,536 | 47.148 → 47.113 | −0.07% | 18.894 → 17.601 | −6.84% |

4 回と 36 回の例はどちらのビルドでも 16/16 組短縮。
36 回の例ではスロット上限を超えていた式が収まり、8,192 件がすべてローカルループで実行された。
この大きさは機械語生成のしきい値より小さい。1 回の対照、逆順との比較、
散らばる列はいずれも再抽出区間が 0 を含む。同順位の JIT は 13/16 組短縮、
区間 −24.09% から −6.87%。通常版は区間が 0 を含んだ。

1,024 件の[命令数](ir.tsv)は 4 回の例で 365,859 → 261,325、
36 回で 21,909,840 → 1,696,212、同順位の整列で 5,283,583 → 4,979,439。
経路は[通常版の前](limit-plain-counters.txt)・[後](shared-plain-counters.txt)、
[JIT の前](limit-jit-counters.txt)・[後](shared-jit-counters.txt)で別に確認した。
[計時](meter.tsv)は 64 起動、103.82 秒。

## 再現

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-repeated-index
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-column-scans/build.sh" "$w" limit shared
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" limit shared
cd "$w/current"
ulimit -s 65536
export YUAMI_CACHE=off YULANG_CACHE=off
args=(four-{1024,8192,65536} one-65536 choose-65536 wide-{1024,8192} order-ties-{1024,8192,65536} order-{scattered,down,late}-65536)
mkdir "$w/inputs"
python3 -B "$d/repeated.py" --inputs "$w/inputs" "${args[@]}"
for name in limit shared; do
    mkdir "$w/$name-ir"
    tasks=({one,four,wide,choose,order-ties}-1024)
    python3 -B "$d/repeated.py" --inputs "$w/$name-ir" "${tasks[@]}"
    bash "$v/2026-12-29-column-scans/ir.sh" "$w/$name-rlib" "$w/$name-ir" "${tasks[@]}"
    grep '^summary:' "$w/$name-ir/"*.cg
    for mode in rlib jit; do
        bash "$v/2026-12-29-stable-order/counters.sh" "$w/$name-$mode-counter" "$w/$name-$mode" "$w/inputs/"*.yu
    done
done
for mode in rlib jit; do
    taskset -c 6-8 nice -n10 python3 -B "$d/repeated.py" "$w/limit-$mode" "$w/shared-$mode" "${args[@]}" > "$w/$mode.csv"
    python3 -B "$d/repeated.py" "$w/$mode.csv"
done
```
