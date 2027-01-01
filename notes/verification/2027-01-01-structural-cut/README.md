# 構造を展開する前の中継点の消去

[設計と適用条件](../../design/2027-01-01-structural-cut.md)。
基準 d49fd005ca、初版 1e5e81effd、管理情報をまとめた最終版 2816100ea2 の比較。
特記のない変更後の数値は最終版による。
標準の型推論で組やレコードの中継に生じる私有の列を消去する。
外側の値の辺、呼び出しの対応と行、存在要求を残す。
CPS と VM は両版で共通である。

## 何が減ったか

[計数コード](work.py)を一時展開した両版に入れ、テスト専用の再実行を含まない
ライブラリで検査した。時刻の計測には別の計数なしの release バイナリを使用する。
点の個数は Graph::port の呼び出し回数であり、試行の後で破棄する分も含む。

[幅と深さを独立に変えた例](../2027-01-01-direct-signatures/paths.py)では
多相関数 hop を d 回通した値を幅 k の組のパターンで受け取る。
k ∈ {2, 4, 8, 16, 32}、d ∈ {0, 1, 2, 4, 8, 16} の全 30 組で
[照合コード](counts.py)により次の等式を確認した。表は d ≥ 1 の場合を示す。

| 計数 | [基準](paths-control.csv) | [変更後](paths-final.csv) | k = 32, d = 16 |
| --- | ---: | ---: | ---: |
| 検査全体の値ポート発行 | 2kd + 4k + 2d + 10 | 5k + 2d + 10 | 1,194 → 202 |
| Width::align で新設した子 | (2d + 1)k | 2k | 1,056 → 64 |
| Width::align で比較のためにたどる宛先欄 | (2d + 2)k | 3k | 1,088 → 96 |

d = 0 では両方とも 4k + 10、k、2k になる。
幅 32、深さ 16 では 32 点のうち 31 点で表を再利用し、992 個の子と
その間の比較を取り除いた。計画のために 68 点の表を 1 回用意する。
[恒等関数の転送だけを深くした例](../2027-01-01-symbolic-values/chain.py)では
深さ 0 から 32 の 7 本で [12 点](forward-control.csv)から
[10 点](forward-final.csv)へ変わる。最後の組の 2 列で深さによらず 1 回共有する。
既に直接一般化できる定義は前回同様にそのまま公開する。

## 一般入力

統計の実例 3 本と他の実例・生成例を合わせた 43 本を同じ順に検査した。
本数が少ない特定の構文だけを対象にした分岐はない。
[入力一覧と生成手順](reproduce.sh)の files と [時間計測の組分け](../2026-12-31-main-inference/probe.rs)
を参照。

| 観測 | [基準](control.csv) | [変更後](final.csv) |
| --- | ---: | ---: |
| 値ポート発行 | 567,453 | 567,306 |
| 整列で新設した列 | 41,770 | 41,623 |
| 整列でたどる宛先欄 | 64,591 | 64,480 |
| solve | 10,000 | 10,000 |
| グラフの複製 | 9,812 | 9,812 |
| 複製時の点数の和 | 850,117 | 850,117 |

変更後は 15 本で計画のための表を作り、641 回、延べ 20,261 点を対象にした。
これに先立つ候補探索や全ての関連表の参照はこの数に含まれない。
10 本の 55 回の共有で 147 点を省いた。うち stationarity は 56 点、
regression は 40 点、pcatools は 20 点。狭い要求に含まれないキーがあれば
外側の表を引き続き新設するため、発行を省いた列と走査を省いた欄の数は異なる。

整列時の子は元の発行数の約 7.36% で、今回取り除いたのは全体の約 0.026%。
幅と深さの積を消せる条件があっても、一般入力の大半の発行と複製を残している。
この割合は時間の内訳を表さない。

## 成立範囲の確認

- [Lean](../../../lean/Yulang/PrivateStructuralCut.lean) で前順序の消去則、
  各具体化の独立性、共通の中継点を残す条件、使用位置の追加の供給と要求の反例を扱う。
  merge_fork は入口と出口の個数を固定しない。既存の要求に重ねるときの
  最小解の対応には下方閉性が要る。任意の最小解の存在は仮定していない。
- [Rust の試験](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/width/cut/tests.rs)
  は公開点 2 個と候補 2 個の自己辺を除く全 4,096 通りで、公開点が関わる到達関係を検査する。
  逆順の展開、4,096 列の上限と超過、単一の要求を妨げる別の入力・用途・書き込み・注釈、
  正規化前の上限、広いレコードの中間の欄を共有したときの論理番号、保存スロットも検査する。
- ここでの形式化と有限の試験から、全ての Rust の観測に対する同値性や、
  推論全体の計算量の上界は従わない。

## 差分

43 本の --check の出力は全行一致。
[入力生成](reproduce.sh)で従来の 11,881 件に
[経路と障害](obstacle.py) 643 件、[レコードの要求](records.py) 960 件を加えた。
各入力の推論の公開情報と通常の検査、Script と CPS の観測を含む --report 出力を
cmp で照合し、全 13,484 件で新旧が一致した。表はその後に
[分類器](../2026-12-31-main-inference/compare_reports.py)で調べた両版共通の内訳である。

| 同じ版の中での分類 | 従来集合 | 経路と障害 | レコード | 合計 |
| --- | ---: | ---: | ---: | ---: |
| 同じ出力 | 5,750 | 420 | 324 | 6,494 |
| 同じ中断 | 12 | 0 | 0 | 12 |
| 拒否 | 6,109 | 223 | 613 | 6,945 |
| CPS 対象外 | 9 | 0 | 23 | 32 |
| 実行結果の相違 | 1 | 0 | 0 | 1 |

receiver0647.yu は両版で Script と CPS が 1 と改行を出力し、CPS がさらに Err(Invalid)
を返す。既知の相違が残る。この調査では実行機を変更していない。
裸の空リストを二種類の要素型で使える入力と、恒等関数を経由して拒否される入力も
別々に比較した。親の実引数への無条件の置換を避ける理由の一つである。

## 割当

[基準](alloc-control.csv) と [初版](alloc-initial.csv) の累計要求は
9,206,677 回から 9,207,605 回、1,084,275,969 バイトから 1,084,959,107 バイトへ増えた。
差は 928 回、683,138 バイト、約 0.063% の増加である。
省略位置や候補の一覧等に追加の割当がある。最大同時使用量は未計測。

初版では探索の各点とクラスの分類を別々の表に置き、省略位置のベクトルを
グラフ本体に追加した。最終版では代表点に分類を記録し、探索表は 64 点まで
関数内に置いてそれを超えるとヒープを使う。省略位置は組の射影と共通にし、
記録のないグラフでは確保しない。64 は記憶域の境目で、これを超えても
同じ推論規則を使う。初版と最終版の 43 本、転送 7 本、組の転送 30 本の
計数 CSV は全行一致した。割当の計数はこれとは別に行った。

[最終版](alloc-final.csv)では 9,206,745 回、1,084,519,791 バイトだった。
初版から 860 回、439,316 バイトを削減した。基準と比べると 68 回、
243,822 バイト（約 0.022%）の増加が残った。

## 経過時間と CPU 時間

WSL2、rustc 1.100.1、yu-core の syntax、release、mimalloc。
入力読み込みと標準 Prelude の準備は計時外に置き、検査ごとにドライバーを作る。
通常の check_at に型表示なしで渡す。キャッシュは無効化し、比較する両プロセスを
同じ論理 CPU 4 に固定する。43 本を 20 群にまとめ、群ごとの反復回数で補正して
一巡分を合算する。変化率は各組の比から求め、負が短縮を示す。
環境は他の作業と共用で、周波数やほかのプロセスは固定していない。

[初版 3 組](initial.jsonl) は 1 組のウォームアップ後の CPU 時間で、
変化率の中央値が +3.677% と小さく振れも大きかった。
[追加 2 組](initial-extra.jsonl)を含めた 5 組では、CPU 時間の変化率が
+3.677%（−0.889% から +17.509%）、経過時間は +3.688%
（−2.719% から +16.155%）だった。20 群中 6 群では CPU 時間が
全ての組で増加し、他の入力にもかかる費用を削減する判断をした。
初版と最終版の実験間で絶対時間は比較しない。

[最終版 3 組](final.jsonl)は同じ基準に対して独立にウォームアップを行った。

| 43 本の一巡 | 基準の中央値（最小～最大）ms | 最終版の中央値（最小～最大）ms | 組ごとの変化率の中央値（最小～最大） |
| --- | ---: | ---: | ---: |
| CPU 時間 | 1,105.385（1,067.491～1,127.888） | 1,113.782（1,093.793～1,158.308） | +2.464%（−1.251%～+4.788%） |
| 経過時間 | 1,105.554（1,078.895～1,131.242） | 1,114.773（1,094.068～1,166.018） | +1.406%（−1.456%～+5.469%） |

**一般入力での高速化は確認できず、遅くなる傾向が残った。**
最終版の CPU 時間の変化率の中央値は 20 群中 17 群で正になり、
7 群では 3 組とも増加した。全組で短縮した群はなかった。
合計の変化率の範囲はゼロをまたぐため、遅くなる幅も確定できない。
組の転送で消した積の項から一般入力の速度は推定できない。
計数の結果と合わせ、展開段階の変更だけを一般向けの高速化として採用する根拠は得られなかった。
基準でも最後まで残る制約の数や、一度の複製で本当に参照した点の割合は未計測である。

計時は初版 2 プロセス 32.583 秒、追加 3 プロセス 16.133 秒、最終版
2 プロセス 16.575 秒。計 7 プロセス、65.291 秒で終了した。

## 実行した検査

- cargo fmt --check、cargo xtask check-graph、cargo check --locked --workspace。
- yu-core の syntax で関係する 32 件、これを含むライブラリの ::syntax:: で
  1,020 件成功、17 件 ignore。統合試験 28 対象で 2,386 件成功、1 件 ignore。
- lean/ で lake build --wfail、lake env lean --trust=0 Audit.lean、
  Lean CI にある --trust=0 --run の 24 本。新しい 39 定理の依存公理は
  propext、Quot.sound、Classical.choice の範囲。Classical.choice は exits_iff のみ。
  cut、fanout、fanin、calls と Demand 名前空間の 11 定理は公理なし。

ライブラリと統合試験のコマンドを示す。

```bash
cargo test --locked --lib -p yu-core --features syntax -- ::syntax:: --test-threads=2
cargo test --locked -j2 --features syntax -p yu-core --no-fail-fast \
  --test script_rows --test script_lists --test script_methods --test script_order \
  --test script_casts --test script_poly --test script_arrays --test script_weak \
  --test script_shape_diagnostics --test script_apply --test script_patterns \
  --test script_handlers --test scalar_choice_bindings --test tuple_choice_bindings \
  --test reference_member_selection --test cli_realms --test script_choice --test role_demand \
  --test role_receiver_constructors --test role_receiver_patterns --test script_operation_callbacks \
  --test script_reference_annotations --test union_roles --test script_incremental --test script_modules \
  --test script_rule --test script_bind --test script_surface -- --test-threads=3
```


## 再現

リポジトリのルートから次を実行する。保存した CSV の検算と時間の再集計はビルド不要。
[検査の手順](reproduce.sh)は指定した二つのコミットを一時ディレクトリに展開する。
通常は出力照合と計数だけで、時間を取る場合は MEASURE を指定する。
初版との比較には INITIAL=1 を使う。時間計測の回数は
[計測の規則](../../../rules/performance.md)に従い、追加は初回の結果が不明瞭な場合に限る。

```bash
D=notes/verification/2027-01-01-structural-cut
M=notes/verification/2026-12-31-main-inference
python3 -B "$D/counts.py" "$D"
python3 -B "$M/work.py" compare "$D/alloc-control.csv" "$D/alloc-final.csv"
python3 -B "$M/summary.py" "$D/initial.jsonl" --extra "$D/initial-extra.jsonl" --suite
python3 -B "$M/summary.py" "$D/final.jsonl" --suite
python3 -B "$M/summary.py" "$D/final.jsonl" --suite --wall

bash "$D/reproduce.sh"
# 再計測する場合はこちらを実行する
MEASURE=1 CPU=4 bash "$D/reproduce.sh"
```
