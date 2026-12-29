# 次の行から参照できない値を引き取る

[計画](plan.md)に沿い、[循環バッファ](../2026-12-30-recursive-window/README.md)
の内部で二つの距離が異なるとき、遠い方の子の値を使い終える時点で引き取る。
近い方だけ借用し、引き算はオペランドの元の順序を保つ。
葉の混ざる端部や同じ位置を二度使う場合は従来と同じ。整数の演算回数は変わらず、
多倍長整数を複製していた桁数に比例する作業を減らす。

[LastUse.lean](LastUse.lean) の `lastUse`、`take` で遠い子が最後の使用であることと、
近い方と格納位置が異なることを `--trust=0`、警告エラー化で検査した。
公理は `propext` と `Quot.sound`。Rust のメモリ管理、多倍長整数の実装は対象外。

## 確保要求と時間

[集計器](count.rs)は標準アロケータの成功した確保、ゼロ初期化付き確保、再確保を
数え、再確保は新しい大きさ全体を加算する。入力ごとにコンパイルと 1 回の予熱を
終えた後、結果の文字列化を含む 1 回の実行中に数えた。
[前](prior.tsv)と [後](later.tsv)の 26 件を全桁照合した。
60,000 項では 121,396 → 955 回、316,702,381 → 490,277 バイト。
合計した要求量からピークの占有量は推定できない。

[時間](table.md)は別に CPU 8 固定、release JIT、キャッシュ無効で
各開始位置から 15 項、5 回の予熱と本測定 10 回を 3 周。
[1,125 件](times.csv)を別の倍加法で全桁照合した。計時外で結果を文字列化。
60,000 項付近の中央値は変更前 `previous` 26.602 ms、変更後 18.338 ms、
同じ `num-bigint` の Rust 16.718 ms、Node 39.587 ms、Python 40.313 ms。
比較対象は二項を持って線形に進める。Yuami は二分岐を列として実行した。
各プロセスの割り当てや OS の負荷による変動を含む。

[Memcheck](memory.txt)は無効なアクセスと確定・間接リークが 0 件、
`possibly lost` は 12,717 バイト。[台帳](meter.tsv)は 78 起動相当、16.68 秒。
ほかに変更前の回数集計 1 起動は経過時間の記録がない。

## 再現

`EXAMPLES` は元の比較用プログラムの絶対パス。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-reuse-integers
root=$v/2026-12-30-recursive-window
base=$v/2026-12-30-integer-subproblems
link=$v/2026-12-29-word-counts/link.sh
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
(cd lean && export LEAN_PATH="$w" &&
  lake env lean --trust=0 -DwarningAsError=true -R "$base" -o "$w/IntegerSubproblems.olean" "$base/IntegerSubproblems.lean" &&
  lake env lean --trust=0 -DwarningAsError=true -R "$root" -o "$w/Window.olean" "$root/Window.lean" &&
  lake env lean --trust=0 -DwarningAsError=true "$d/LastUse.lean")
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" rolling reuse135
python3 -B "$d/inputs.py" "$w/inputs"
bash "$root/build.sh" "$w/reuse135-jit" "$w/times"
cd "$w/current"
ulimit -s 65536
export EXAMPLES YUAMI_CACHE=off YULANG_CACHE=off
for name in rolling reuse135; do
    bash "$link" "$d/count.rs" "$w/$name-jit" "$w/$name-count"
    "$w/$name-count" "$w/inputs/"*.yu
done
bash "$link" "$v/2026-12-30-wide-rows/check.rs" "$w/reuse135-jit" "$w/check"
valgrind --leak-check=full --smc-check=all-non-file --errors-for-leak-kinds=definite,indirect --error-exitcode=61 "$w/check" "$w/inputs/"*.yu
export YUAMI_PREVIOUS=$w/rolling-jit/yuami
taskset -c 8 python3 -B "$root/compare.py" "$w/times" "$w/reuse135-jit/yuami" 130 1000 4096 16000 60000
```
