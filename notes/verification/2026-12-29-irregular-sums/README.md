# 条件付きの合計で値の選択を先にする

[計画](plan.md)。[前回の fused](../2026-12-29-selected-sums/README.md)は値の比較と更新を
一度に行う。選択が不規則な入力の改善が小さかったため、選択後に常に同じ加減算を
行う方法を試した。[小規模実験](probe.rs)の[記録](probe.csv)で `noise` の中央値は、
条件付き加算 231.6 µs、選択後に加算 93.3 µs（予熱 12 回、計時 120 回）。
この実験は有限の入力で行った。

## 条件

加算の見送りでは −0.0、累計からの減算の見送りでは +0.0 を使う。
符号付きの零を保ち、各回の演算を一つずつ行う。加算の順序を変更しない。
右辺から累計を引く場合、乗除算、初期値が NaN の場合は元の経路を使う。
これにより選択がないときは初期 NaN のペイロードも残る。

[NeutralRows.reduce と untouched](Neutral.lean) は正規化後に単位元となることと、
更新が正規化と両立することを仮定する。`lake env lean --trust=0 -DwarningAsError=true`
で前者は公理なし、後者は `propext`。IEEE 演算についての仮定の適用は別途確認する。
単体テストには符号付きの零、非正規化数、正負の無限大、NaN、更新なしを含めた。

## 測定

[最初の案](neutral.patch)は比較結果を行ごとに分岐の向きと照合した。
[時間](neutral.txt)は `noise` で −18.86% だったが、`rare` と `alt` では
+7.64% と +12.00%。この形は採用しなかった。
`choice` では `ece7954253` の実装で条件の向きを先に決め、
`select_unpredictable` で加減算に渡す値を選ぶ。具体的な命令の選択はコンパイラによる。

20 万行の入力、計時区間と環境は[前回](../2026-12-29-selected-sums/README.md)と同じ。
`fused` と各版を別々に測り、ABBA と BAAB 各 64 組、他に予熱 2 組。
[全入力の照合](choice-full.txt)、[計数器](choice-observe.txt)、[時間](choice.txt)、
[Ir](ir.tsv)、[採用案](choice.csv)と[試作](neutral.csv)の標本を収録した。

| 加減算 | fused → choice (ms) | 変化 | 短縮 | Ir |
|---|---:|---:|---:|---:|
| 正の値 | 0.174 → 0.144 | −17.04% | 118/128 | 1,683,424 → 1,815,454 |
| 正の値以外を引く | 0.153 → 0.126 | −17.70% | 123/128 | — |
| 符号が不規則 | 0.445 → 0.159 | −64.26% | 126/128 | 1,673,122 → 1,823,105 |
| 全行 | 0.150 → 0.129 | −13.88% | 117/128 | — |
| 1021 件につき 1 件 | 0.184 → 0.157 | −14.58% | 109/128 | 1,523,381 → 1,823,081 |
| 一つおき | 0.151 → 0.130 | −13.95% | 109/128 | 1,624,581 → 1,824,581 |

命令数は増えても実時間が短縮した。`noise` で連続 4 組単位の再標本化 5,000 回の
中央 95% は −66.11 ～ −61.67%。分岐予測の失敗回数は直接計測していない。
逆向きの減算の差は −0.10%。
[7 処理系での比較](../2026-12-29-count-comparison/README.md)は別の系列で行った。

## 再現

[計時枠](meter.tsv)は 69 起動、116.36 秒。
`fused` の命令数は[前回](../2026-12-29-selected-sums/ir.tsv)に取得済み。
リポジトリ直下から実行する。

```bash
v=notes/verification
d=$v/2026-12-29-irregular-sums
p=$v/2026-12-29-selected-sums
exe=$(mktemp)
rustc --edition 2024 -O "$d/probe.rs" -o "$exe"
nice -n9 taskset -c 8 "$exe"
bash "$v/2026-12-29-selected-indices/replay.sh" "$d" "$p/sums.py" fused choice \
  take skip right noise dense empty rare alt scale items grow
```

最初の案は [versions.sh](versions.sh) の `choice` に
`git -C "$w/choice" apply --no-index < "$d/neutral.patch"` を適用してからビルドする。
