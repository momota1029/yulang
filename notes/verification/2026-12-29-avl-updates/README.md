# AVL 木の更新で高さと件数を再利用する

[計画](plan.md)に沿い、[辞書](../../../lib/std/data/map.yu)の置換時には
左右の木を保持して代表キーと値を差し替え、同じ高さと件数を引き継ぐ。
釣り合いを調べる際は各子の高さと件数を一度に読む。回転せずに済む場合、
その情報だけで節点を作れる。木の探索と再構成は各 O(log n)。
旧版を持つ別名と比較関数の呼び出し順を保つ。

[Update.lean](Update.lean) で、木の任意の位置で左右を保って値を置換した
場合の高さ・件数の保存、通常の節点での計算式、中間順での前後の列の保持を確認した。
`--trust=0` で 3 補題の依存は `propext` と `Quot.sound`。
回転全般やソース実行の証明は含まない。
また、構築子を使わずに `map::size` などを参照するとフィールドの照合に失敗した。
[モジュールと宣言済みの構造](../../../crates/yu-core/src/effect/nominal/syntax/script/text.rs)
で所有を検査する述語をレジスタ変換からも呼ぶ。
[回帰](../../../crates/yu-core/tests/script_rows/ordered.rs)と
[経路一覧](routes.txt)で辞書と集合の参照を確認した。
`v_mod_ref` と `v_plain_use` は引き続きスクリプトを使う。

## 検索と更新

[入力と集計](update.py)で文字列リストの生成後から辞書の完成までを測る。
毎回、全キーと頻度を辞書順で照合した。
WSL2、Core i7-12700 の CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`、
キャッシュ無効。2 組予熱後に ABBA と BAAB を各 8 組、組内は版ごとの 2 回の平均。
表は 16 組の中央値 (ms)。
[要約](jit.txt)に範囲、組ごとの差、連続 4 組ずつ 5,000 回再標本化した
増減率の中央 95% を、[CSV](jit.csv) に各回の ns を載せた。
共有環境での変動を含む。

| キーの分布 | 回数 | 変更前 | 変更後 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| 1,000 候補 | 375 | 17.212 | 14.636 | 14/16 |
| 1,000 候補 | 3,000 | 154.951 | 131.027 | 16/16 |
| 1,000 候補 | 6,000 | 292.113 | 252.375 | 16/16 |
| 全て新規 | 3,000 | 211.366 | 178.971 | 16/16 |
| 16 候補 | 3,000 | 43.926 | 35.674 | 16/16 |
| 1 種類 | 3,000 | 11.822 | 11.013 | 16/16 |

[観測前](jit-before-counters.txt)と[観測後](jit-after-counters.txt)も同じ入力を使う。
公開関数への適用に先立ち、木の関数を同じスクリプトに置いて比較した。
[高さと件数をまとめて読む試作](cached.txt)では 3,000 回が
142.641 → 117.798 ms。[子の件数を改めて比較する案](count.txt)では
94.480 → 96.632 ms、新規は 155.993 → 164.502 ms で、こちらは採用しなかった。
[前者](cached.csv)と[後者](count.csv)は別の測定なので各組の中で比較する。
置換の有無を組で返す試作は型検査で棄却した。

## 提供された入力全体

`words` の時刻読み出しを外した実行の [変更前](before-words-counts.txt) と
[変更後](after-words-counts.txt)で 3,000 語の命令列は 326 → 362 個、
実行した呼び出しは 457,565 → 233,657 回。
時計と出力を含めた[別測定](words.txt)は 3 組、各プロセス 5 回予熱と 10 回計測。
Python の答えとの照合を含め、[各回の値](compare.csv)を保存した。
中央値と範囲は 122.285 (117.792–135.094) → 102.699 (99.249–115.536) ms。
[計時記録](meter.tsv)は棄却分と計時の前後の観測を含め 45 起動、171.81 秒。
提供されたソースは収録せず、`EXAMPLES` に `yu/` を含むディレクトリを渡す。

```bash
set -eu
v=$PWD/notes/verification
d=$v/2026-12-29-avl-updates
base=$v/2026-12-29-word-counts
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" maps cached
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off MAP="$w/maps/lib/std/data/map.yu"
ulimit -s 65536
keys=(words-{375,3000,6000} {new,few,one}-3000)
taskset -c 6-8 python3 -B "$d/update.py" --trial "$w/maps-jit" original:cached "${keys[@]}" > "$w/cached.csv"
taskset -c 6-8 python3 -B "$d/update.py" --trial "$w/maps-jit" cached:count words-3000 {new,few,one}-3000 > "$w/count.csv"
taskset -c 6-8 python3 -B "$d/update.py" "$w/maps-jit" "$w/cached-jit" "${keys[@]}" > "$w/jit.csv"
for t in cached count jit; do
    python3 -B "$d/update.py" "$w/$t.csv"
done
mkdir "$w/public"
python3 -B "$d/update.py" --inputs public "$w/public" "${keys[@]}"
for t in maps cached; do
    bash "$base/link.sh" "$base/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" counts "$w/public/"*.yu
done
if test -n "${EXAMPLES:-}"; then
    python3 -B "$base/parts.py" "$EXAMPLES" "$w/input"
    for t in maps cached; do
        "$w/$t-routes" counts "$w/input/"pure-*.yu
    done
    "$w/cached-routes" routes "$EXAMPLES/yu/"*.yu
    taskset -c 8 python3 -B "$base/compare.py" "$EXAMPLES" "$w/timed" "$w/maps-jit/yuami" "$w/cached-jit/yuami" words
fi
```
