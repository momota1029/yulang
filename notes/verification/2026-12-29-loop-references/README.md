# トップレベルと捕捉した参照の更新

[前段](../2026-12-29-ordered-steps/README.md)の計算式を
トップレベルの `for` に書くと、行ごとに実行する状態が残った。
[調査](plan.md)で `Step` から `Leave` までを比較すると、更新先が `Local` のときだけ
最後の書き込みを認識していた。`71b9540eec` は `Global` と `Up` も対象に含める。
同じ入力でコンパイル済みのプログラムを呼び直しても、アドレスを再利用しない。

`Machine::cell` は各走査の入り口で、生きている区切りから実際の保存先を求める。
外側の命令にある同じ参照の読み出しだけを累積値に対応させる。
複数の書き込み、他の参照の読み出し、途中の副作用、ネストしたフィールドへの更新などを
単一の最終代入と見なさない。もとの数値表現で処理を完了できる場合だけ更新を確定する。
[Cell.lean](Cell.lean) は同じ場所への書き込みと読み出しに関する 3 条件の下で、
成功した走査の末尾だけの書き込みが各行での更新と等しいことを扱う。
`--trust=0`、警告のエラー化、`#print axioms` で検査し、公理は `propext`。
実際の参照の識別とハンドラの復元まで含む証明ではない。

## どの処理が実行されたか

[変更前](before.txt)と[変更後](after.txt)は 523 行で計時と別に取得した。
`xs[i+1] - xs[i-1]` を 2 回の演算で累積する場合の `checked_steps` は、
`global` と `captured` が 0 → 523、`local` は 523 のまま。
2 変数を更新する例は `local_steps` が 523 のまま。
[整数の例](plain.yu)が `checked_steps` に入るという予想は外れ、
従来の `batch_elements` がすでに全 2,609 行を処理していた。
新しいテストではこの処理と、隣接要素を読むループの動作を分けて確認する。

## 比較

[入力](cells.py)は準備した 20 万行。初期値 0.0 の `s` に対して
`s + xs[i+1] - xs[i-1]` を計算する。`mask` は 0 より大きい値を数える。
比較の基準は `paired`、候補は `cells`。[測定条件](../2026-12-29-offset-reads/README.md)に
従い、CPU 8 で ABBA と BAAB 各 24 組、予熱 2 組。出力は Python の計算値と照合した。

| 例 | 命令数 前 → 後 | 中央値 ms 前 → 後 | 変化 | 短縮した組 |
| --- | ---: | ---: | ---: | ---: |
| トップレベル | 574,604,745 → 563,856 | 58.444 → 0.331 | −99.43% | 48/48 |
| 外側の変数を捕捉 | 587,407,277 → 566,684 | 56.920 → 0.315 | −99.45% | 48/48 |
| 正の値を数える | 388,115,674 → 26,006,771 | 36.406 → 1.995 | −94.52% | 48/48 |
| 関数のローカル変数 | 564,932 → 564,922 | 0.328 → 0.347 | +5.54% | 20/48 |
| 整数の加算 | 1,796,691 → 1,796,691 | 0.150 → 0.153 | +2.20% | 20/48 |
| 2 変数を順に更新 | 23,406,735 → 23,406,752 | 1.808 → 1.602 | −11.39% | 30/48 |

[範囲と再標本化](run.txt)、[生データ](run.csv)、[命令数](ir.tsv)。
末尾 3 行は命令数がほぼ変わらず、時間の区間も 0% を含む。
[計測記録](meter.tsv)は 25 起動、合計 97.87 秒。

## 再現

```bash
set -euo pipefail
ulimit -s 65536
v=$(realpath notes/verification)
c=$v/2026-12-29-column-scans
d=$v/2026-12-29-loop-references
w=$(mktemp -d)/runs
bash "$d/versions.sh" "$w"
bash "$c/build.sh" "$w" paired cells
cd "$w/finish"
mkdir "$w/inputs"
python3 -B "$d/cells.py" --inputs "$w/inputs" 523
nice -n9 taskset -c 6-8 python3 -B "$d/cells.py" 48 "$w/paired-rlib" "$w/cells-rlib" > "$w/run.csv"
python3 -B "$d/cells.py" 48 "$w/run.csv"
for t in paired cells; do
    bash "$d/observe.sh" "$w/observe" "$w/$t-rlib" "$d/plain.yu" "$w/inputs/"*.yu
    mkdir "$w/$t-ir"
    python3 -B "$d/cells.py" --inputs "$w/$t-ir" 200000
    bash "$c/ir.sh" "$w/$t-rlib" "$w/$t-ir" global captured local increment two mask
done
python3 -B "$v/2026-12-29-offset-reads/counts.py" "$w/"{paired,cells}"-ir"
```

## 統合検査

添字、二更新、参照の変更を合わせ、JIT の入れ子の列照合も修正した状態で検査した。
`syntax,pdf,jit` の lanes 47 件、cps_runtime 513 件、script_rows 1,150 件が通った。
通常構成の対象集合は 3,745 件成功、15 件 ignored、math_pdf は別に 267 件成功。
機能を絞った union_image 10 件、fmt、依存グラフ、workspace と最小構成の check、
Playground とエディタの wasm32 check も通った。集合には重複がある。
全機能の組合せや全パッケージの全テストを網羅していない。
