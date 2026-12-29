# 文字列キーの辞書をレジスタで実行する

[計画](plan.md)に沿って実行経路を調べた。提供された 13 入力で、
変更前にスクリプト実行を選ぶのは `words` のみ。時刻を読む箇所を含む元の
入力は変更後に 344 命令のレジスタプログラムとなる。

`std::data::map` と `std::data::set` をレジスタ変換の対象に含めた。
非公開の木の宣言を読み込み、そのモジュールの本体内だけで
開かれた構築子を、構築・照合の両方で所有者まで含めた名前にする。
呼び出し側の同名の型や構築子、組み込みの選択肢を上書きしない。
辞書未使用時にはモジュールの読み込み表を 1 回調べる。
[Owner.lean](Owner.lean) は検査済みの所有者と名前の組に対して
同一キーの選択、非公開キーの分離、別モジュールとの非一致、継承先への解決を確認する。
`--trust=0` で 4 補題の依存は `propext` のみ。
文字列の符号化、ソースからの導出、呼び出しの実行はこの補題の範囲外。
[回帰テスト](../../../crates/yu-core/tests/script_rows/ordered.rs)で、
比較関数の呼び出し順、代表の置換、削除、中断と複数回の再開を
スクリプトとレジスタの通常実行・観測実行で照合した。
汎用の `for` など対象外の構文はスクリプトで扱う。

## 辞書の更新

[処理を分けた入力](parts.py)。キー作成、既存値の検索と永続辞書の更新、
順序付きの畳み込みをそれぞれ計時した。WSL2、Core i7-12700、
CPU 8、Rust 1.100.1、release、`syntax,pdf,jit`、キャッシュ無効。
入力長ごとに 5 回予熱後 10 回の中央値 (ms)。
[変更前](reference.txt)と[変更後](selected.txt)に各区間の範囲、
[前](reference.raw)と[後](selected.raw)に照合値と各区間の ns を残した。

| 件数 | キー作成 | 検索・更新 | 畳み込み |
| ---: | ---: | ---: | ---: |
| 375 | 0.237 → 0.236 | 40.517 → 12.762 | 0.401 → 0.514 |
| 750 | 0.439 → 0.475 | 78.132 → 29.888 | 0.671 → 0.897 |
| 1,500 | 0.944 → 0.934 | 178.710 → 67.477 | 1.143 → 1.470 |
| 3,000 | 2.057 → 1.971 | 391.420 → 152.593 | 1.600 → 1.731 |
| 6,000 | 3.943 → 4.617 | 798.885 → 307.203 | 1.753 → 2.021 |

各入力の更新は O(log n) の探索を 2 回含む。3,000 語で
[観測](word-counts.txt)した呼び出しは 457,565 回、リストの再利用は 2,999 回、
記録された複製要素は 0。畳み込みの時間には小幅な増加が残る。

## 入力全体と対照

[実行手順](compare.py)は提供された 2 回分のファイルを読み、計測部分だけを 15 回に展開する。
1 入力 1 プロセスで出力を含む時計を使い、予熱 5 回、計測 10 回を 3 組。
新版・旧版の実行順を入力と組ごとに交代し、遅い回も除外せず、
各回の答えを同梱の Python 実装で得た値と照合した。
[全結果](compare.txt)と[各回の ns](compare.csv)を参照。
`words` の中央値は 399.781 → 134.922 ms。3 組の中央値は旧版
560.754、394.378、333.000 ms、新版 169.549、122.749、134.922 ms。
上の区間測定とは別実行で、共有マシンの負荷も変動している。

両版でレジスタを使う 12 入力は[別の手順](pairs.py)で時計を外した。
同じ 2 プロセスを保ち、答えを含む全実行を外から計時する。
2 組予熱後、ABBA、BAAB 各 8 組、各組内で 2 回の平均。
[結果と範囲](pairs.txt)、[各回の ns](pairs.csv)を参照。
`fib` の +30.46% はここでは 0.805 → 0.796 ms で再現しなかった。
`exit` は 17.626 → 19.172 ms、`nondet` は 30.474 → 28.364 ms。
この 2 入力には辞書がなく、後者の差も前者の増加も原因を特定していない。

[計時記録](meter.tsv)は起動数を上限で記録し 122 起動、163.67 秒。
レジスタ専用の測定で旧版の `words` が対象外となった試行を含む。
完了した 7 入力を残し、残る 5 入力を別途測った。
再現時の `EXAMPLES` は提供された `yu/` を含むディレクトリを指す。
提供物はここに含めず、入力の展開や結果の書き込みには別の場所を使う。

```bash
set -eu
: "${EXAMPLES:?}"
v=$PWD/notes/verification
d=$v/2026-12-29-word-counts
w=$(bash "$d/versions.sh" "$(mktemp -d)/work")
ln -s "$w/old" "$w/control"
bash "$v/2026-12-29-native-indexed-loops/build.sh" "$w" tworuns maps
cd "$w/current"
export YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
python3 -B "$d/parts.py" "$EXAMPLES" "$w/input"
for t in tworuns maps; do
    taskset -c 8 "$w/$t-jit/yuami" run "$w/input/parts.yu" > "$w/$t.raw"
    python3 -B "$d/parts.py" "$w/$t.raw"
    bash "$d/link.sh" "$d/routes.rs" "$w/$t-jit" "$w/$t-routes"
    "$w/$t-routes" routes "$EXAMPLES/yu/"*.yu
done
"$w/maps-routes" counts "$w/input/"pure-*.yu
taskset -c 8 python3 -B "$d/compare.py" "$EXAMPLES" "$w/timed" "$w/tworuns-jit/yuami" "$w/maps-jit/yuami"
taskset -c 6-8 python3 -B "$d/pairs.py" "$EXAMPLES" "$w/tworuns-jit" "$w/maps-jit" > "$w/pairs.csv"
python3 -B "$d/pairs.py" "$w/pairs.csv"
```
