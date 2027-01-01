# 直接一般化と構造型の要求の共有

基準は b634615622。ea9127bd01 で[記号式からの直接一般化](../../design/2027-01-01-direct-signatures.md)、
eca29d41cd で[レコードと組の存在要求の共有](../../design/2027-01-01-shared-requirements.md)
を入れた。以下の変更後の計数は両方を含む。CPS や VM のコードは変更していない。

## 本推論で何が変わったか

[変更前の内訳](profile/README.md)は最も内側の成分に仕事を帰属させている。
スキームを公開した定義 8,726 件のうち、リスト・積・列挙・Packed を含む単独定義が 7,011 件、
それらの処理が 382,641 点を占めた。追加義務のないスカラーの入出力形は 689 件。
この分類は公開後の観測であり、直接一般化できる定義数を示すものではない。

[変更前](control.csv)と[変更後](final.csv)で 43 本を同じ順に通常のライブラリで検査した。
統計・生物情報の例 3 本、番号付きの例 23 本、tools/script-time の 4 本と
[生成した 13 本](../2026-12-31-main-inference/programs.py)である。カウンタは一時ソースのみに追加し、
時間計測用のバイナリと分けた。検査中に捨てる試行も含む。

| 観測 | 変更前 | 変更後 |
| --- | ---: | ---: |
| 値ポートの発行 | 567,601 | 567,453 |
| solve_body への進入 | 10,283 | 10,263 |
| Graph::solve への進入 | 10,020 | 10,000 |
| 上下限の検査 | 14,874 | 14,854 |
| グラフの複製 | 9,812 | 9,812 |
| スキームの具体化 | 26,329 | 26,329 |
| 記号式による本体の読取りの試行 | 572 | 803 |
| 個別のキーを辺で調べた回数 | 43,012 | 7,585 |
| 初めて到達した要求の登録 | 18,186 | 18,186 |

- 6 本で 20 件を直接一般化した。呼出しの置換は 27 件が直接一般化へ移り、閉じた呼出しで
  257 件が従来どおり残る。定義の各仮引数を新規変数にせず、出口へ届く入力と定数を一度集める。
  未参照の入力にも検査は残す。単純な仮引数、リテラル、括弧、両枝のある条件式、
  追加義務のない既知の呼出しに限る。注釈、再帰、捕捉、効果、辞書、変換などは元の判定へ戻す。
- 20 本で存在要求を集合として渡した。空の要求も含め 18,186 回の転送に幅の総和が 33,180。
  複数キーの索引を作ったのは 5,828 回で 18,514 キー。
  探索の森の構築で 30,494 辺を見る。従来の空要求の伝搬でも先行辺をたどっていた。
  保留した 4,416 辺で 7,350 キーを調べ、新たな追加で 235 回のキー別の辺処理が発生した。
  これらを合算して時間や割当を推定することはできない。

## 二つの規模試験

[恒等関数の転送](../2027-01-01-symbolic-values/chain.py)は深さ 0, 1, 2, 4, 8, 16, 32 を調べた。
[基準](forward-control.csv)でも各段で呼出しを置換済みで、値ポート 18 点、solve 3 回は変わらない。
[直接一般化](forward-final.csv)は二つの定義を直接公開し、全ての深さで 12 点、solve 1 回となる。
使用位置と配送の記録は各段に残る。

[組の転送](paths.py)では幅 k を 2, 4, 8, 16, 32、深さ d を 0, 1, 2, 4, 8, 16 とした。
30 本について[照合コード](counts.py)で次の等式を確認した。この入力では組を分解するパターンと
呼出しの境界にそれぞれ要求がある。

| 操作 | [基準](paths-control.csv) | [変更後](paths-final.csv) |
| --- | ---: | ---: |
| キー別に辺を調べる回数 | k(2d + 2) | 0 |
| 要求集合を共有する回数 | 0 | 2d + 2 |
| 共有時に索引を作るキー数 | 0 | 2k |

k = 32, d = 16 で 1,088 回のキー別の判定が 34 回の共有と 64 キーの索引化になった。
一方、値ポートは 1,197 点から 1,194 点にしか減っていない。30 本すべてで
変更前の発行数は 2kd + 4k + 2d + 13、変更後は 2kd + 4k + 2d + 10 と一致した。
この一致は上記の入力範囲の観測で、任意のプログラムについての式ではない。とくに
`Width::align` が構造を受け取った各端点で各要素のポートを発行する部分は残る。
そのため、このプログラムの推論全体の次数が下がったとは言えない。

## 再現

リポジトリのルートから実行する。既定では時間計測は行わない。
[生成と比較](reproduce.sh)は二つのリビジョンを一時領域に展開してビルドする。
[作業量](work.py)は展開したソースでのみ計数する。作業量の照合だけなら保存済み CSV を読める。

```bash
D=notes/verification/2027-01-01-direct-signatures
python3 -B "$D/counts.py" "$D"
bash "$D/reproduce.sh"
```

## 検査と診断

[比較器](../2026-12-31-main-inference/compare_reports.py)に入れる前に各組の全行を cmp で比較する。
43 本を使う --check と、従来の 11,441 件に[直接一般化の入力](direct_cases.py) 410 件、
[組の転送](paths.py) 30 件を加えた --report 11,881 件が新旧で一致した。
公開型を含む検査、診断、Script と CPS それぞれの実行観測を含む。

| 同じ版内での分類 | 件数 |
| --- | ---: |
| 全経路で拒否 | 6,109 |
| 同じ出力 | 5,750 |
| 同じ中断 | 12 |
| CPS 対象外 | 9 |
| 実行系間の差 | 1 |

`receiver0647.yu` では両版とも Script が 1 と改行を出力し、CPS は Err(Invalid) を返す。
[従来の検証](../2027-01-01-symbolic-values/README.md)にもある差である。
新規 440 件のうち 304 件は実行結果が一致し、136 件は全経路で拒否した。

- cargo fmt --check、cargo xtask check-graph、cargo check --locked --workspace を実施。
- yu-core の syntax 特徴でライブラリの関連 26 件、::syntax:: の 1,014 件が通過。後者の 17 件は既定で除外。
  結合テスト 28 対象で 2,386 件通過、1 件は既定で除外。対象は下記のとおり。
- lean/ で lake build --wfail、lake env lean --trust=0 Audit.lean、CI の --run 24 本。
  新規の 21 定理で報告された依存公理は propext、Classical.choice、Quot.sound の範囲。
  記号式の抽象判定と、処理が完了する場合の要求の最小閉包を扱う。Rust と Lean の対応は未証明。

```bash
cargo test --locked -p yu-core --lib --features syntax -- ::syntax:: --test-threads=2
cargo test --locked -p yu-core --features syntax --no-fail-fast \
  --test script_rows --test script_lists --test script_methods --test script_order \
  --test script_casts --test script_poly --test script_arrays --test script_weak \
  --test script_shape_diagnostics --test script_apply --test script_patterns --test script_handlers \
  --test scalar_choice_bindings --test tuple_choice_bindings --test reference_member_selection \
  --test cli_realms --test script_choice --test role_demand --test role_receiver_constructors \
  --test role_receiver_patterns --test script_operation_callbacks --test script_reference_annotations \
  --test union_roles --test script_incremental --test script_modules --test script_rule \
  --test script_bind --test script_surface -- --test-threads=3
```

## 時間と割当

**一般入力での高速化は確認できなかった。** 43 本全体で対ごとの変化率の中央値は
CPU 時間 +0.972%（範囲 −2.842% から +7.854%）、経過時間 −0.223%
（−0.987% から +7.654%）。大きな 3 本を除いた 40 本の CPU 時間では +4.150%
（−3.411% から +6.606%）。20 群のうち CPU 時間の変化率の中央値が負のものは 4 群。
branches と projections は 5 組とも増えた。型検査全体の高速化を理由に main に取り込む根拠は得られなかった。

| 組 | 基準 CPU ms | 変更後 CPU ms | 変化 | 基準経過 ms | 変更後経過 ms | 変化 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2071.108 | 2091.238 | +0.972% | 2110.707 | 2097.964 | −0.604% |
| 2 | 1604.974 | 1559.366 | −2.842% | 1606.241 | 1590.382 | −0.987% |
| 3 | 1655.661 | 1709.840 | +3.272% | 1656.854 | 1730.443 | +4.442% |
| 4 | 1439.923 | 1553.012 | +7.854% | 1443.575 | 1554.068 | +7.654% |
| 5 | 2890.929 | 2885.056 | −0.203% | 2908.082 | 2901.597 | −0.223% |

WSL2、rustc 1.100.1、yu-core の syntax 特徴、release、mimalloc、論理 CPU 4 に固定。
他の作業と同居し、CPU とメモリを占有していない。YUAMI_CACHE と YULANG_CACHE を off にし、
読込済みの入力について Prelude::check_at(text, Some(path), false) を比較した。
[ハーネス](../2026-12-31-main-inference/probe.rs)は群と回ごとに先行する版を交替する。
各版の 20 群それぞれを一巡当たりの時間に直し、同じ回の合計どうしを比較した。
中央値の比と対ごとの変化率の中央値は異なる。小さい入力の集計は各回で先頭の
stationarity、regression、pcatools を除いた和を使う。

[最初の 3 組](control.jsonl)の CPU 変化は正負にまたがり、
[2 組追加](extra.jsonl)した。各プロセスで最初に一巡を予熱し、sample 0 は集計から除いた。
時間計測は 2 プロセス 30.330 秒と追加の 3 プロセス 23.086 秒の計 5 プロセス、53.416 秒。
割当は別に一度だけ[基準](alloc-control.csv)・[変更後](alloc-final.csv)を検査した。
割当・再割当要求の回数は 9,222,128 から 9,206,599、要求バイト数は 1,085,764,672 から
1,084,275,833 に減った。同時使用量は未計測。

次の一行目は既存データの集計、二行目はビルドを含む再測定である。
通常の再測定は EXTEND を付けず、3 組で判断が付かない場合だけ延長する。

```bash
python3 -B notes/verification/2026-12-31-main-inference/summary.py "$D/control.jsonl" --extra "$D/extra.jsonl" --suite
MEASURE=1 CPU=4 bash "$D/reproduce.sh"
```
