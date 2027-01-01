# 整列後の変更履歴と分岐する頂点表

2027-01-01。比較元は `704da6887b`、[変更履歴を使う版](trail.patch)は `83abe884ec`、
共有する頂点表を加えた版は後者に[差分](overlay.patch)を適用したもの。
[設計と前提](../../design/2026-12-31-probe-sharing.md)、
[前回の配列全体の共有](../2027-01-01-first-solve/README.md)。

**どちらの試作も既定には採用しなかった。** 仮検査の記録数と分岐時の複製は
減ったが、43 本全体の CPU 時間は安定して短くならなかった。

## いつ共有できるか

- **順番に解く場合**。既定候補の仮検査から継続へ移る際、整列済みの
  制約と現在の解をその場に置く。枝ごとに上限を変更した点と旧値を記録し、
  演算に伴う下限、除算の印、入力列の末尾の変更も記録する。
  巻き戻しは逆順であり、同じ点への複数回の書き込みを許す。
  上限を再利用できるときは値を交換して前向きの変更列を作る。
  新辺を得る送信元は交換前に選ぶ。既存の上限が変わらなかった点にも新しい
  供給元ができる。非正規の上限では従来の順序で再検査する。
  通常の確定処理は履歴を持たない型 `()` を使う。
- **親と子が同時に必要な場合**。分岐時に頂点表の基底を共有し、
  初めて可変参照を取った頂点をその枝の表に移す。追加した頂点は枝の末尾に置く。
  再分岐では変更点の表と末尾を複製する。添字で読み出すたびに、共有部分なら
  変更点の検索が必要になる。切り詰めた後に同じ番号を再発行する場合は新しい末尾を読む。
  共有するのは頂点表で、辺や待ち行列を含むグラフ全体の複製はなくならない。

いずれの方式も試行の途中の解を他の使用位置に流用しない。
メソッド選択、効果、未使用の定義の検査順、通常の check の範囲は変更しない。

## 作業量

[計数器](instrument.py)は[既存の計数](../2027-01-01-avoid-inference/entry/instrument.py)
の後に作業用アーカイブにだけ挿入した。[入力別の表](branches.csv)の先頭 43 本は
examples 26 本、tools/script-time の 4 本と
[生成プログラム](../2026-12-31-main-inference/programs.py) 13 本である。
後続の 80 本は回帰用。大きい 3 本は stationarity、pcatools、regression の順に開き、
直前の標準環境を再利用できないようにした。

| 43 本 | 比較元で保存した頂点数 | 枝の変更記録数 |
| --- | ---: | ---: |
| 演算選択のない 112 回 | 4,674 | 432 |
| 演算・比較のある 232 回 | 16,722 | 5,413 |
| 合計 | 21,396 | 5,845 |

保存件数は 72.7% 減った。変更前は表全体の退避、変更後は上限の変更または
演算出力の変更ごとに 1 件を数える。同じ点の複数回の更新を含む。要素の大きさが
異なるため、そのままバイト数の比にはできない。演算要求など別表の退避は残る。
この仮検査を通ったのは 43 本中 8 本。全グラフの分岐は 9,812 回で、
うち 3,979 回は選択用。仮検査回数とグラフ分岐回数は別の計数である。

全 123 本で入口までと後段を含めた 50 項目の計数、各分岐の回数と範囲が
3 版で一致した。頂点表の共有を加えた版でも、履歴の件数は同じだった。
123 本全体のうち、追加した 80 本はこの仮検査を通っていない。

| 分岐時と編集時の頂点数 | 43 本 | 大きい 3 本以外の 40 本 |
| --- | ---: | ---: |
| 比較元で分岐時に複製した頂点 | 821,977 | 25,597 |
| 頂点表共有版で分岐時に複製した変更点と末尾 | 110,854 | 2,282 |
| 同版で初めて可変参照を取った際の複製 | 245,605 | 7,347 |
| 同版の上記 2 項目の和 | 356,459 | 9,629 |

43 本の上記の和は比較元より 56.6% 小さい。比較元の分岐時の複製は
大きい 3 本が 796,380 点（96.9%）を占める。分岐時の項目は
`Graph::snapshot` で数えた。編集時の項目は全枝で変更点の表に初めて入れた回数を
含み、代入後の値が元と同じ場合も数える。ハッシュ表の余白、再配置、
別の直接 clone、頂点以外の配列などは含まない。メモリの総量は比較していない。

## 実行用検査の時間

Linux、Core i7-12700、rustc 1.100.1、release、syntax、mimalloc。
[同じ比較器](../2027-01-01-shared-providers/prepare.py)を版ごとに用意し、
標準 Prelude を一つ開き、原文の読み込みを済ませた状態で
`run_selected(text, Some(path), false, true, ...)` を呼んだ。
入口で空の結果を返し、後段の検査が終わるまでのスレッド CPU 時間を測る。
コンパイルの準備も含む。実際のプログラムの実行と出力、ディスクキャッシュ、
配布時の検査済み情報の埋め込みは含めない。通常のプロセス内の再利用は有効。

[最初の比較](paired.jsonl)は stationarity → regression → pcatools の順。
[3 版の比較](three.jsonl)は stationarity → pcatools → regression → pcatools の順で
2 度の pcatools は平均して 1 本分とした。[順番を制御するスクリプト](../2027-01-01-first-solve/cold.py)
で各入力の 3 版の実行順を全 6 通りに変えた。いずれも論理 CPU 8 に固定し、
最初の 1 組を捨てた。入力群ごとの時間を繰り返し数で割ってから足し、
shared32 は別に記録した。増減率は組内での比較元に対する比から算出した。
正の値は時間の増加を示す。別作業のビルドが並行しており、CPU 時間にも
負荷の影響が残った。記録の `baseline` は比較元、`candidate` は変更履歴版、
`hybrid` は頂点表共有も加えた版を指す。

| 入力 | 比較先 | 組数 | 増減率の中央値 % | 最小〜最大 % |
| --- | --- | ---: | ---: | ---: |
| 同じ環境を連続、43 本 | 変更履歴 | 3 | −2.55 | −5.74〜+7.06 |
| 大きい 3 本を除く 40 本 | 変更履歴 | 3 | +12.47 | +3.20〜+29.83 |
| 環境を交互、43 本 | 変更履歴 | 6 | +1.47 | −8.51〜+10.41 |
| 同上 | 頂点表共有も追加 | 6 | +2.78 | +1.15〜+8.53 |
| 大きい 3 本を除く 40 本 | 変更履歴 | 6 | +2.41 | −24.83〜+14.97 |
| 同上 | 頂点表共有も追加 | 6 | +3.98 | −4.16〜+15.87 |
| [低負荷時の追試](repeat.jsonl)、43 本 | 変更履歴 | 6 | +2.00 | −1.17〜+13.04 |
| 同上 | 頂点表共有も追加 | 6 | +7.83 | +4.32〜+12.83 |
| 大きい 3 本を除く 40 本 | 変更履歴 | 6 | −3.54 | −14.32〜+1.52 |
| 同上 | 頂点表共有も追加 | 6 | −2.95 | −11.52〜+7.39 |

3 版の最初の比較で 43 本の合計の中央値は比較元 1,539.0 ms、変更履歴版
1,505.7 ms、頂点表共有版 1,600.9 ms。ビルドの負荷が落ちた時点で
同じ 6 通りを繰り返すと順に 1,588.6 ms、1,650.7 ms、1,702.9 ms。
各版の中央値同士の比と、対応する各組の増減率の中央値は異なる。
各入力と入口までの時間は[集計器](../2027-01-01-first-solve/times.py)で確認できる。

大きい 3 本を含む全 43 本で頂点表共有版は 3 版比較の 12 組とも CPU 時間が増加した。
変更履歴単独では短縮と増加が混在し、同じ環境を繰り返し使えるかでも
傾向が変わった。頂点表の検索、書き込み、レイアウトやコード生成の差の寄与は
この実験では切り分けていない。いずれも既定に採用せず、`72e967a4fc` で
Rust と生成器を比較元に戻した。

## 照合と再現

3 版で 43 本と shared32 の通常検査結果を比較した。さらに
[7,416 本の比較](reports.txt)で検査の成否、公開情報、診断、Script と CPS の
実行結果の記録が版間でバイト単位で一致した。共通して 4,347 本を拒否、
3,046 本は両実行系で出力が一致、12 本は同じ中断、10 本は CPS 対象外。
`receiver0647.yu` は Script で 1 と改行、CPS で Invalid となる既存の差が残る。

変更履歴版で `cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --locked --workspace` が成功した。以下の syntax 単体テストは
1,037 件成功、17 件無視、298 件は範囲外。頂点表共有版の単体テストは
`::rows::graph::` に限定して 262 件成功。変更履歴版の同範囲は 261 件成功。
4,097 点での疎な更新、非正規のマスク、入れ子の枝、上限が不変な除算の行、
共有後の切り詰めと再発行を試した。

Lean は `lake build --wfail`、`lake env lean --trust=0 Audit.lean`、
[CI](../../../.github/workflows/lean.yml) の 24 本の実行例が成功。
`RunRustUpper.lean --write` で生成し、再照合も行った。
[ValueCheckpoint](../../../lean/Yulang/ValueCheckpoint.lean) の
Trail.twice、restore、nested は propext、Quot.sound に依存し、
Trail.append、writes と Overlay.start、reuse は propext のみ。
Overlay.step、trace は propext、Classical.choice、Quot.sound に依存する。
表のモデルと実装の対応、ソース全体の健全性は未証明である。

既定に戻した後も `cargo fmt --check`、Lean のビルド、
`lake env lean --trust=0 --run RunRustUpper.lean` と公理監査が成功した。
`crates/` と `lean/Yulang/RustUpper.lean` に比較元との差はない。

リポジトリのルートで実行する。[再現手順](reproduce.sh)は 3 版を独立した
一時ディレクトリに展開する。記録だけを見る場合は 2 行目で再集計できる。

```bash
dir=notes/verification/2027-01-01-branch-state
python3 -B "$dir/../2027-01-01-first-solve/times.py" "$dir"/{paired,three,repeat}.jsonl
bash "$dir/reproduce.sh" /tmp/yu-branch-report 8
```

Rust のテストは以下の対象を指定した。

```bash
export RUST_MIN_STACK=33554432 YUAMI_CACHE=off YULANG_CACHE=off
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast \
    --test script_rows \
    --test script_lists \
    --test script_methods \
    --test cli_cps \
    --test script_order \
    --test script_casts \
    --test script_poly \
    --test script_arrays \
    --test script_weak \
    --test script_shape_diagnostics \
    --test script_apply \
    --test script_patterns \
    --test script_handlers \
    --test scalar_choice_bindings \
    --test tuple_choice_bindings \
    --test reference_member_selection \
    --test cli_realms \
    --test script_choice \
    --test role_demand \
    --test role_receiver_constructors \
    --test role_receiver_patterns \
    --test script_operation_callbacks \
    --test script_reference_annotations \
    --test union_roles \
    --test script_incremental \
    --test script_modules \
    --test script_rule \
    --test script_bind \
    --test script_surface -- --test-threads=3
```

変更履歴版で上記の結合テスト 29 対象は 2,479 件成功、1 件無視。
頂点表共有版では結合テスト全体は実行していない。
変更履歴版の release は単体テスト 3 件の追加前に作り、試作の本体にほかの差がないことを
照合した。再現用のスクリプトは `git archive` した比較元に試作のパッチを適用する。
アーカイブでの適用とソースの一致、計数器の挿入、構文と記録の再集計を検査した。
スクリプトにまとめた後は全ビルドを一括で再実行していない。

計測回数を増やしてよいという依頼者の回答に基づき、計数 4 プロセス、
時間比較は 2、4、4 プロセス（後二つでは制御用の Python を含む）の計 14 回。
時間は計数が約 75、42、23、19 秒、比較が約 41、70、74 秒の計約 5 分 44 秒。
ファイル作成〜更新時刻の差または実行時の計時で見積もり、ビルドと正しさの照合は除外した。
最初の 3 組では大きい 3 本の有無で傾向が逆転したため、標準環境を交互に変えて
全順序を測った。並行するビルドの影響を分けるため同じ比較をもう一度行った。
頂点表共有版の初回の計数では全行出力後にシェルの終了コード 143 が返った。
同じバイナリで再計数し、正常終了と両方の出力ファイルのバイト一致を確認した。
再現手順は計数のやり直しを含まない。
