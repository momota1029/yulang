# 保留したフィールド読み取りの判定とグラフの複製

2027-01-02。**今回は 4 案とも本体への取り込みを見送った。**
フィールドの読み取りが多い生成例では複製を省く効果が出たが、
43 入力全体に対する短縮は確認できなかった。

比較元は `1af6009aabe8dfaf42821be130e63e885affaf92`。
判定を変える 1 案と、既存の判定を保つ 3 案を比較した。`marks` は公開する型が変わるため棄却した。
`consume` は既存の選択条件を保ち、確定前のグラフを保存する費用を減らす。

## 読み取りだけを解く 161 組

[前回の分類](../2027-01-02-inference-retries/pending.csv)を
[計装](trace.py)と[集計](read.py)で細分した。`Graph` を複製するときに引き継ぐ番号ごとに、
選択用 `solve_from` の直後の同じ番号の呼び出しが通常の `solve_from` になった組を調べた。
さらに `solve_in` の呼び出し履歴、ポートの個数と保留辺の列を比較した。
番号が同じでもグラフの中身は変わる。`ReceiverCut` から直接 `solve_inner` に入る場合などは
この数に含まれない。[pairs.csv](pairs.csv) の `none` は対になる呼び出しがない場合を含む。

変更前の 43 入力で `supplied.reads` の入口は 426 回、既存の一括処理が成功したのは 180 回。
残る 246 回のうち 161 組は、同じ呼び出しの中でポート数を保ち、元の保留辺の後に
全読み取りの `(source, row)` を同じ順に足した（`ordered=1`）。`stationarity` 67 組、
`regression` 48 組、`pcatools` 46 組。選択前に宣言の所有者や積が分かっていた受け手は 0 個。

| [読み取りの処理](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/handler/fields.rs) | 組 | 読み取り |
|---|---:|---:|
| 積が判明し、変換なしでレコードとして接続 | 41 | 61 |
| いったん保留し、他の選択も進まなかったため要求として接続 | 120 | 225 |

宣言、メソッド、変換を選んだ例はこの中にはない。136 組に既定値、75 組に共有値、
23 組に保留した呼び出し、23 組に参照、1 組に添字書き込みがあった（重複あり）。
この 161 組の選択用グラフでは `Envelope::build` の試行が 236 回、
`solve_inner` と `align_products` が各 111 回。判定の開始前に受け手を調べる費用はここに含めない。
照合したのは各解決の入口の保留辺。幅の照合中に派生した辺や出力計画の同一性は導けない。

## 既定値と共有値を含むときにも判定を省く案

[marks.patch](marks.patch) では、スカラーの既定値が結びうる両端と共有値の根に印を付け、
他の構築子の同値類に影響が届かない読み取りに一括処理を試す。
このために作った構造は失敗後の通常の判定に渡さない。
[ReadSupport.lean](ReadSupport.lean) の `untouched` は供給と追加辺をすべて覆ったときの不達を、
`all_record` は各読み取りの操作が同じという仮定の下で順に処理した結果の一致を扱う。
この条件から、接続する前の判定が成功するとは言えない。

[equality.yu](equality.yu) の局所的な `Eq` と `get` が反例になる。
`check_at(..., true)` と `inspect_at` は変更前の `test` には `None` を返す。
`marks` では両方とも `Some("bool -> 'a -> (bool, ('a | int))")` を返した。
[グラフ単体の例](marks-tests.rs)では `x` の読み取り結果 `t` に対する等値比較が、
接続前は下限を持たず未解決になる。`x` に整数を供給する辺を先に足すと解決する。
関係ない共有値を一つ置くだけで試作の対象に入る。言語仕様上どちらを選ぶかには立ち入らない。
この試作の時間は測らなかった。

## 公開前のグラフをそのまま使う案

[既存の再収集の条件](../../design/2026-12-31-probe-sharing.md)を
[フィールドの読み取り](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/handler/supplied.rs)にも適用した。
読み取りだけの一回分が全て未確定か全てレコードで、変換や先行する試行がない場合に限る。
元の順に辺を加えて解決し、全ての受け手に積があることを確認する手順は同じ。
[再収集](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/source/recollect.rs)が可能な
非再帰の単独宣言だけ、グラフの複製を省く。その他は従来通り複製を使う。

失敗したら直ちにその解決から出る。依存を止めた位置と観測列を戻し、元の宣言をもう一度収集する。
再試行は禁止し、通常の解決で診断を得る。`consume` と `outline` ではメソッドと読み取りでこの処理を共有した。
成功時は保存用グラフの複製と一部の表の共有化を 1 回省く。
適用可否の検査は定数時間。失敗すると宣言の収集を 1 回余分に行うため、拒否例では遅くなりうる。

[CollectionReplay.lean](../../../lean/Yulang/CollectionReplay.lean) の `equivalent` は外部状態の回復と
収集結果の再現を仮定した結果の一致、`costs` は試行数と複製数の境界を扱う。
Rust の操作が仮定を満たすことや言語全体の健全性は未証明。
`lake env lean --trust=0` と `#print axioms` で、`equivalent` と `untouched` は公理なし、
`costs` は `propext` と `Quot.sound`、`all_record` は `propext` を確認した。

## 作業量

[work.csv](work.csv) の `all` は 43 入力の合計。個別には読み取りが現れた群だけを表示。
`envelope` は構築の試行、`model_ports` はその入口のポート数の総和。`snapshot` は
[Graph::snapshot](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/sites.rs) の呼び出し数。

| 処理 | 変更前 | marks | consume |
|---|---:|---:|---:|
| 読み取りを一括処理 | 180 | 279 | 180 |
| 読み取りのための判定 | 246 | 147 | 246 |
| solve_from | 9,761 | 9,662 | 9,761 |
| solve_inner | 8,731 | 8,696 | 8,731 |
| align_products | 9,030 | 8,995 | 9,030 |
| envelope | 11,061 | 11,098 | 11,061 |
| model_ports | 670,690 | 674,196 | 670,690 |
| snapshot | 6,634 | 6,621 | 6,496 |

`marks` で減った 99 回は 246 回全体に対する差。`append` は 161 組から 82 組になり、
このうち 14 組では混在した読み取りが途中まで解決したため、次の通常解決までの追記順は
最初の要求順と違う。`consume` では 161 組の分類と順序も変わらなかった。
複製の削減は `records` 128 回、`stationarity` と `pcatools` が各 5 回。

## 時間

WSL2、Core i7-12700、CPU 10 固定、rustc 1.100.1、`--locked --release -p yu-core --features syntax --lib`、
mimalloc。標準環境とソースを読み込んだまま、キャッシュを無効にした別々のプロセスで、
入力ごとに新しいドライバの `check_at(..., false)` を呼ぶ。計装なし。型推論以外の検査時間も含む。
20 群の中で小分けにして先行側を交替し、ウォームアップ 1 組の後に最大 5 組を計測した。
最初の 3 回の比較は各 5 組、最後の `reads` は 2 組が完了した。
各群の時間を反復数で割ってから合計し、対ごとの変化率を取る。表は中央値と最小・最大（%）。
負値が短縮。大 3 群は `stationarity`、`regression`、`pcatools`、
`records` は [レコードを渡す関数 128 個](../2026-12-31-main-inference/programs.py)。
残り 16 群では読み取りの一括処理が呼ばれていない。メソッドの処理は通りうる。

[初回](timings.csv) は大 3 群を各 6 回、`fit` を 2 回、`records` を 96 回とした。
[追加比較](paired.csv) は `fit` の変化が大きかったため、大 3 群を各 12 回、`fit` を 32 回にした。
両方とも `records` を 24 分割した。初回と追加比較は同じ実行ファイルを使った。

| 案 | 対象 | 経過時間 | スレッド CPU |
|---|---|---:|---:|
| consume 初回 | 全 43 入力 | +2.94 [−1.61, +9.92] | +2.24 [−1.60, +10.34] |
| | 大 3 群 | +0.09 [−0.71, +9.56] | +0.10 [−1.27, +10.10] |
| | records | −5.30 [−7.88, −2.49] | −5.33 [−6.73, −4.11] |
| | 残り 16 群 | +9.90 [−7.63, +16.96] | +9.92 [−7.64, +15.73] |
| consume 追加 | 全 43 入力 | +0.39 [−1.31, +2.31] | +0.74 [−1.36, +2.18] |
| | 大 3 群 | +0.06 [−1.94, +3.02] | +0.26 [−1.87, +2.88] |
| | records | −6.01 [−8.84, −1.94] | −5.95 [−7.96, −4.29] |
| | 残り 16 群 | +1.70 [+0.25, +4.39] | +2.13 [+0.10, +3.89] |
| outline | 全 43 入力 | +1.42 [+0.05, +6.85] | +1.13 [−0.84, +6.54] |
|  | 大 3 群 | +1.67 [−1.74, +6.33] | +1.56 [−1.43, +6.04] |
|  | records | −6.19 [−10.03, −1.64] | −6.20 [−10.03, −5.69] |
|  | 残り 16 群 | +2.81 [−0.86, +8.78] | +1.43 [−0.78, +8.40] |

`consume` は `records` で 10 組とも短縮したが、残る 16 群の合計は 9 組で増えた。
そこで [outline.patch](outline.patch) で選択の 2 関数を `solve_in` の外に保った。
[3 回目](outline.csv) は追加比較と同じ反復で変更前と比較した。複製や解決の手順は
`consume` と同じで、作業量の計数は繰り返していない。

| release のバイト数 | 変更前 | consume | outline |
|---|---:|---:|---:|
| `solve_in` の機械語 | 108,384 | 109,200 | 105,056 |
| 入口のスタック確保 | 18,344 | 18,376 | 18,344 |
| 検査器全体のファイル | 47,641,408 | 47,644,280 | 47,647,240 |

`nm -SC` のシンボル長と `objdump -d` の関数先頭で `%rsp` から引いた量を読んだ。
後者にはレジスタ退避と呼び出し先の使用分を含めない。`outline` では `reads` が 1,532、
`finish` が 3,909 バイトの独立した関数になった。命令配置や他プロセスの影響を分離していない。

[最後の比較](reads.csv) の [reads.patch](reads.patch) では、メソッド処理を比較元に戻し、
既存の `Trial` の適用を読み取りに広げる変更だけを残した。
追加比較と同じ条件。`solve_in` の機械語は 108,656 バイト、
入口のスタックは 18,376 バイト、検査器全体は 47,644,296 バイト。
読み取りの判定と複製条件は `consume` と同じ。計数は `consume` で行った。

| 案 | 対象 | 経過時間 | スレッド CPU |
|---|---|---:|---:|
| reads | 全 43 入力 | −0.86 [−6.51, +4.79] | +0.22 [−0.68, +1.13] |
|  | 大 3 群 | −0.27 [−7.74, +7.20] | −0.09 [−1.10, +0.93] |
|  | records | +1.34 [−4.05, +6.73] | −2.89 [−4.75, −1.03] |
|  | 残り 16 群 | −1.29 [−2.20, −0.38] | +1.39 [+0.98, +1.80] |

## 採否

- `marks` は等値比較を含む関数の公開型に影響するため却下。読み取り結果を供給する前の判定が
  成功する条件を別に確かめる必要がある。
- `consume` と `outline` は生成例 `records` で 15 組全てが短縮した一方、
  43 入力を一巡した経過時間が 13 組で増えた。適用例の多い入力だけで採用を決めない。
- `reads` の計測中には同じマシンで複数のビルドとテストが走った。300 秒で打ち切り、
  [記録](reads.csv) の `sample=0` はウォームアップ、1 と 2 は完了、3 は途中。
  この比較の表には完了した 2 組だけを使った。全体の経過時間は +4.79% と −6.51%。
  改善とも悪化とも判定できない。再開時はこの案を負荷の低い環境で先に測る。

[追加比較の理由と予算](plan.md)。作業量の計測は 4 起動で 74.532 秒。
時間比較は各回で制御用 1 と比較用 2 を起動し、
順に 58.559 秒、131.068 秒、164.438 秒、300.016 秒。
合計 16 起動で 728.613 秒。ビルド、テスト、出力だけの比較は含めない。

## 出力と再現手順

[比較用の検査器](../2026-12-31-main-inference/probe.rs) の `--report` で公開型を取る検査と
通常検査、script と CPS の結果を比較した。4 案とも、既存の 7,369 入力と [追加 7 件](cases) で
変更前の記録とバイト単位で一致した。既存の内訳は拒否 4,344、出力一致 3,008、
同じ中断 12、CPS 対象外 4。`receiver0647.yu` の script と CPS の食い違い 1 件は全版共通。
追加分は成功 4 件、拒否 3 件。`optional.yu` は `Unknown("x")` で拒否されるため、
分岐後に読み取りが成功することの確認には使えない。別枠の `equality.yu` は `consume`、`outline`、`reads` で変更前と一致。
この 7,377 入力への一致は全プログラムへの保証ではない。

リポジトリのルートで次のいずれかを選ぶ。`--time` は計数、出力比較、初回の時間計測を含む。
`--paired` は[追加比較](plan.md)、`--outline` と `--reads` は各案の照合と時間比較を行う。
既定は CPU 10。測定用のファイルは一時ディレクトリに置き、終了時に消す。
変更前を `git archive` から復元し、[consume.patch](consume.patch) に `outline.patch` か `reads.patch` を適用する。
これらの版は復元時に Rust 3 ファイルの blob ID を比較する。`marks` は比較元に直接適用する。
検査対象に計数を埋め込むのは `--counts` と `--time` の計数段階だけ。

```sh
F=notes/verification/2027-01-02-inference-fields
bash "$F/reproduce.sh" --summary
bash "$F/reproduce.sh" --patches
bash "$F/reproduce.sh" --test
bash "$F/reproduce.sh" --counts
CPU=10 bash "$F/reproduce.sh" --time
CPU=10 bash "$F/reproduce.sh" --paired
CPU=10 bash "$F/reproduce.sh" --outline
CPU=10 bash "$F/reproduce.sh" --reads
(cd lean && lake env lean --trust=0 "../$F/ReadSupport.lean")
```

`--summary` は保存した CSV の集計のみ、`--patches` は復元と計装のみ。
`--test` は各試作に絞ったテストで、`marks` の反例は「接続の前後で結果が異なる」ことを検査する。

実際の比較では `--counts` と `--time` を別々には回していない。計装はプライベートな
アーカイブにだけ適用した。`--check` の出力は無計装と 3 つの計装版で一致。
単体テストは `marks` で 32 件（反例を含む）、`consume` で 32 件。
`outline` と `reads` は進んだ `106b3e6c19` に変更を載せ、次の対象に絞って検査した。
両方で `--lib` 32 件、`script_rows` 157 件と `script_casts` 12 件が通った。
診断は試行の有無で構造全体を比較し、失敗時の再収集は 1 回だった。
全テスト、全 Lean ターゲット、異なる CPU での比較は行っていない。

```sh
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 RUST_MIN_STACK=33554432
export YUAMI_CACHE=off YULANG_CACHE=off
unset YUAMI_STANDARD_HEADERS
ulimit -s 32768
cargo test --locked -p yu-core --features syntax --lib -j4 -- \
    'source::handler::supplied::tests::' 'source::handler::fields::inputs::' \
    'graph::envelope::' 'source::recollect::' --test-threads=2
cargo test --locked -p yu-core --features syntax -j4 --test script_rows --test script_casts -- \
    'products::' 'parametric::' 'fields::' 'companions::' 'equality_impl::' 'defaults::' --test-threads=2
```

`reads` では同じ版で `cargo fmt --check`、`cargo xtask check-graph`、
`cargo check --workspace -j4` も通った。再現スクリプトは復元と計装、保存表の集計、
反例の出力照合を個別に検査した。ビルドと計測は作業中に段階ごとに行い、
スクリプト全体を通した再計測はしていない。
