# 組版の初回コンパイルで同じ式をたどる回数

[4 ページの原稿](../2026-12-30-typesetting-costs/README.md)を対象に、
Callgrind 3.26.0 で `1bb8792f68` の CLI 全体を一度観測した。
実行した命令は 2,756,365,623。子呼び出し込みで `compile_body` が
2,315,189,461、`solve_with` が 938,253,665、`infer_linked_rows` が
679,244,654、`linked_headers` が 305,537,267。これらの区間には重なりがある。

[一時的な計装](sites.py)で、同じソースの構文ノードを訪れた回数と
関数本体を処理する間の制御命令数の増分も調べた。
4 ページでは `emit_expression` が 22,183 か所で 325,302 回、
2 段落でも 22,183 か所で 325,497 回。`Chains::get` は 221,720 回中
199,099 回がヒットしており、構文情報を保持しても呼び出し先の展開は残る。

[関数別の記録](function.tsv)は、それぞれ制御命令数の増分、回数、
子を含む合計時間 (ms)、[位置から推定した宣言](where.py)と式の先頭。
元のソースのバイト範囲が一意に合う場合だけ対応を示す。親と子を足さない。
`math_parts` が 263,244 命令、`open_child` の 2 呼び出しが合計 200,771 命令、
`tex_relation` が 91,494 命令。特に後二者には同じ字形を扱う処理が入れ子になる。
計装の費用があるため時間は調査用。

[対象別の記録](counters.txt)は各タグの後に位置数、訪問数、時間 (ms)、
命令数の増分（`component` はグループの大きさの合計）、完了かヒットした回数を記した。
[各試行](meter.tsv)では実行後の PDF を元のものと照合した。格子路と図版は
この観測では生成のみを行い、変更前後の照合は次の実験で行った。

## 再現

[準備](../2026-12-30-typesetting-costs/replay.sh)で作ったディレクトリを `w` に指定する。
計装用のソースは空のディレクトリに展開する。

```bash
v=$PWD/notes/verification
d=$v/2026-12-30-print-compiler
export SOURCE_DATE_EPOCH=1800000000 YUAMI_CACHE=off YULANG_CACHE=off
ulimit -s 65536
cp -a "$w/input" "$w/sites"
python3 -B "$d/sites.py" "$w/sites"
bash "$v/2026-12-30-typesetting-costs/build.sh" "$w" sites
cd "$w/pages/paper"
"$w/sites-plain/yuami" article.yu -o "$w/sites.pdf" 2>"$w/visits.tsv"
cmp "$w/sites.pdf" Yuami-default.pdf
python3 -B "$d/where.py" "$w/input/lib/std" "$w/visits.tsv"
valgrind --tool=callgrind --callgrind-out-file="$w/paper.cg" "$w/input-plain/yuami" article.yu -o "$w/initial.pdf"
callgrind_annotate --inclusive=yes --auto=no --threshold=99 "$w/paper.cg"
```
