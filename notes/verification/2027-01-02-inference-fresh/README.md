# 標準環境を作り直したときの型推論と割り当て

2027-01-02。[前回](../2027-01-01-inference-entry/README.md)の測定では
スレッドを作り直しても標準環境は残っていた。今回は大規模な標準ライブラリを使う
3 例で、毎回新しい標準環境を新しいスレッドに作った。構文木の読み込みと型の計算を
各入力でやり直す。プロセスの起動、ファイルの読み込み、標準環境自体の構築は計時外である。

採用したグラフの変更で、3 例合計の初回検査は **5 組とも短縮**し、各組の変化率の
中央値は **−4.29%**。割り当ては 74,907 回、要求量は 8,410,583 B 減った。
一方、同一スレッドで 43 入力を再検査する時間は 5 組中 4 組で増え、中央値は +2.64%。
この経路では悪化の可能性が残る。全体が一律に速くなるという結果は得られていない。

## 試した変更

| 計測名 | リビジョン | 内容 |
|---|---|---|
| control | `b74aed17ecf7d4f6f551196cc8e1649d66e3c65a` | 基準 |
| graph | `4621836ea4bf961c4f295c042470c4bbad9ae629` | 効果の伝播と循環検査。採用 |
| final | `fc51659822be0c5b2008d2196a70a8f2b4a3cd2a` | graph に宣言、仮引数、ローカル変数の読み取りを追加した試作。見送り |

3 版とも時刻と割り当ての計測に使うコピーでのみ
[Prelude](../../../crates/yu-core/src/effect/nominal/syntax/prelude.rs) の `load_standard`
を公開した。公開時に他の変更が先に入ったため、計測用の ID は main の履歴に直接は現れない。
[archive.sh](archive.sh) は main の差分と[試作のパッチ](bindings.patch)を基準版に適用し、
両版の Git ツリー ID を照合する。

### 効果の伝播

[Graph::propagate](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/routes.rs)
は開始位置ごとに一つの操作を伝える。操作の識別子が同じでも、異なる開始位置から届いた
表示名は異なり得る。同じ開始位置から新たに届いた行のうち、初めて操作が見えた行でだけ
ラベルを共有する。2 種類目が届いた行は、その行の先頭のラベルを保ったまま専用の列に移す。
従来の訪問判定、変換、遮蔽、伝播順は維持する。単一の操作が k 行に広がるとき、
ラベル用に k 個の配列を作る処理を共有用の 1 回の確保にまとめる。行を訪問する回数は同じ。
複数の操作が合流する場合には列への移行と、3 種類目以降の追加時の再確保があり得る。

[RowPropagation.exact_of_check](../../../lean/Yulang/RowPropagation.lean) の対象は
入力された表と操作の到達関係である。表示名の共有や Rust の格納形式を保証するものではない。
[テスト](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/graph/project/row_origins/tests.rs)
では別名を持つ同じ操作、循環、分岐、3 種類が合流する行での最初の名前と順序を検査した。

### 型の循環

[Classes::acyclic](../../../crates/yu-core/src/effect/nominal/syntax/script/rows/shape.rs)
の深さ優先探索で 128 個までの印と 4 個までの中断位置を関数内に持つ。
必要な個数がそれ以上のときはヒープを利用する。印が不要な場合の早期終了を残した。
開始点、探索順、子から戻る位置は同じであり、時間と作業領域の漸近的な上限は変わらない。
[DemandCycles.check_iff](../../../lean/Yulang/DemandCycles.lean) の仮定は変えない。
4、5、6、127、128、129、1,024 個の頭を持つ鎖を先頭からたどり、末端を戻す辺の有無を検査した。
短い列を内部に持つ方法の費用は [The Rust Performance Book](https://nnethercote.github.io/perf-book/heap-allocations.html)
も参照。割り当ての減少と時間の短縮を分けて比較した。

### 読み取りの試作

[基準版の割り当て](profile.txt)では、stationarity で 53 回に 1 回、呼び出し元を採取した。
[全 2,531,211 回](profile-count.txt)のうち、[採取](profile.py)して[集計](fold.py)した
47,759 標本中 17,761 件が Rowan の NodeData::new に対応した。この標本数は時間比率を表さない。
また、最内側の関数の集計とグラフを経由した集計は重なる。
宣言に型変数の適用があるかを調べるときに、一階の型変数の有無も同時に読む案を試した。
さらに単純な仮引数やローカル変数の名前を、位置を持つ構文ノードを開く前に読むようにした。
初回 3 例は graph より 147,704 回少ない割り当てで済んだが、graph に対する時間変化は
中央値 +1.95% で 5 組中 3 組で遅くなった。43 入力の再検査も control に対して全組で遅くなった。
各変更の単独の効果は切り分けていない。

## 時間

[測定値](samples.csv)。比較は同じ組で候補を基準で割った変化率を使う。各版の時間の
中央値同士を割った値とは異なる。角括弧内は 5 組の最小と最大。短縮数は graph の経過時間による。
各例での差は大きく振れている。初回 3 例を合計した 5 組がすべて短縮していても、
個々の入力での短縮や、処理系全体での改善は保証できない。

| 区間 | control ms | graph ms | graph 経過時間の変化 % | 短縮数 / 5 | graph CPU 時間の変化 % |
|---|---:|---:|---:|---:|---:|
| 初回 3 例合計 | 1,225.62 | 1,146.32 | −4.29 [−24.52, −1.15] | 5 | −4.58 [−24.54, −1.93] |
| stationarity | 486.79 | 480.04 | −4.90 [−42.15, +11.09] | 3 | −4.92 [−42.19, +9.11] |
| regression | 471.50 | 443.54 | −6.87 [−24.79, +12.81] | 4 | −6.88 [−25.04, +10.79] |
| pcatools | 225.64 | 209.05 | −11.74 [−19.04, +27.60] | 3 | −11.73 [−19.06, +29.77] |
| 同一スレッドで 43 入力 | 740.00 | 759.77 | +2.64 [−1.79, +7.93] | 1 | +1.99 [−4.18, +8.59] |
| うち大規模 3 例 | 555.98 | 559.72 | +2.02 [−1.60, +7.97] | 1 | +0.82 [−4.69, +9.59] |
| 残りの 40 入力 | 175.71 | 177.03 | +1.92 [−2.44, +7.81] | 2 | +1.60 [−2.44, +7.75] |

| 見送った試作 | final ms | 対 control 経過時間の変化 % | 対 graph 経過時間の変化 % |
|---|---:|---:|---:|
| 初回 3 例合計 | 1,249.95 | −9.64 [−13.74, +5.44] | +1.95 [−9.88, +19.71] |
| 同一スレッドで 43 入力 | 765.65 | +3.98 [+0.73, +8.25] | +2.57 [−3.66, +7.90] |

### 割り当て

[control](control.csv)、[graph](graph.csv)、[final](final.csv) で各 1 回。
[カウンタ](../2027-01-01-inference-reuse/allocation.py)は再確保を新しい大きさの
要求 1 回と数える。初回 3 例の後に、別の標準環境を持つ主スレッドで 43 入力を一巡した。
時間の再検査にはこの区間に相当する予熱分を含めない。

| 区間 | 単位 | control | graph | final |
|---|---|---:|---:|---:|
| 初回 3 例 | 回 | 6,325,852 | 6,250,945 | 6,103,241 |
| 同 | 要求 B | 835,465,895 | 827,055,312 | 817,607,978 |
| 43 入力の一巡 | 回 | 6,206,236 | 6,148,962 | 6,012,515 |
| 同 | 要求 B | 824,478,675 | 818,359,929 | 809,627,033 |

各初回検査の直後に残った要求サイズの増分は順に 25,346,310、25,348,003、9,265,383 B。
主スレッドでの一巡直後は 33,598,991 B。いずれも 3 版で同じだった。
再利用を待つヒープ領域やピーク RSS は含まない。

## 条件と再現

Linux x86_64、WSL2、Core i7-12700、Rust 1.100.1、mimalloc。
`cargo build --locked --release -p yu-core --features syntax --lib` に計測器をリンクした。
配布用の埋め込み記録は使わず、`YUAMI_CACHE=off YULANG_CACHE=off`。
[計測器](../2026-12-31-main-inference/probe.rs)と[初回の変更点](measure-prep.py)を参照。
各版のプロセスを CPU 10 に固定した。[実行順](time.py)は入力、反復、分割したバッチごとに
3 版の順列を切り替えた。前回のばらつきを考慮し、予熱 1 組と本測定 5 組。
同じホストで別のビルドと検査も進んでおり、負荷は一定ではなかった。

[43 入力](../2027-01-01-inference-cold/paths.sh)は examples 26 例、tools の 4 例、
生成 13 例である。20 組の各計測値をバッチの反復数で割って合計した。
small、wide、weak、fields の 4 例は別に測った。初回の区間は
[stationarity](../../../examples/stats/stationarity.yu) 522 B、
[regression](../../../examples/stats/regression.yu) 778 B、
[pcatools](../../../examples/bioc/pcatools.yu) 1,264 B をそれぞれ 1 回ずつ検査した。
スレッドを作成し、標準環境を用意した後で計時を始める。`Prelude::check_at` による
構文解析、リンク、型推論、結果の破棄までを `Instant` と `CLOCK_THREAD_CPUTIME_ID`
で測った。スレッドの終了、標準環境の破棄、入出力は計時外である。

[実行時間](times.txt)はプロファイル 1 回、割り当て 3 回、時刻比較 3 プロセスと
その制御 1 プロセスを合わせた 8 起動で 70.068 秒。ビルドと正しさの検査を含まない。
`stats.py` は保存値だけで実行できる。`reproduce.sh` は main の履歴、利用できる
CPU 番号、Python 3、GNU addr2line と glibc の backtrace が必要である。

```bash
W=notes/verification/2027-01-02-inference-fresh
python3 -B "$W/stats.py" "$W"
CPU=10 bash "$W/reproduce.sh"
```

## 照合と検査

### 型推論の変更

標準環境の可視性を変更しない通常の release ビルドで control と graph を照合した。
`--check` 43 入力と `--public` 50 入力に加え、以下の `--report` 計 12,187 件が
バイト単位で一致した。集計も前回と一致したので同じファイルを参照する。

- [既存の集合](../2027-01-01-inference-entry/differential.txt) 11,003 件
- [カーソル](../2027-01-01-inference-entry/cursors.txt) 395 件
- [位置](../2027-01-01-inference-entry/sites.txt) 314 件
- [オペランド](../2027-01-01-inference-entry/operands.txt) 474 件
- [入れ子の注釈](../2027-01-01-inference-entry/annotations.txt) 1 件

比較対象は受理・拒否、警告、診断位置、公開型、Script と CPS の各実行記録。
両実行系の間には従来からの差がある。receiver0647.yu では双方が `1\n` を出力し、
Script が成功して CPS は `Err(Invalid)` となる。CPS の対象外も含む。
再現スクリプトの照合器は比較先のファイル名に final を使う。その入力リビジョンは graph である。

### CLI の期待出力

[コールバックのテスト](../../../crates/yu-core/tests/grouped_arrow_formals.rs)の
`grouped_callback_formals_match_at_the_cli_boundary` が、初めに試した版と
変更前の `b74aed17ec` で同じように失敗した。未使用の名前付き関数に型エラーがある場合に、
エラーが出る前の `say 3` の出力を想定していなかった。

[仕様 §2.1](../../../spec/02-declarations.md#実行と残りの型検査確定) は、実行後に残りの
型検査でエラーが出ても、それまでの出力を残すと定めている。
[実行の根からの検査](../../design/2027-01-01-run-partition.md)が `b005a5279f` で導入され、
[同じ順序の検査](../../../crates/yu-core/tests/script_order.rs)がある。
名前付き関数の本体を使わない 4 例では `3\n` が残る。初期化時のラムダと実際に呼び出す
関数の 2 例では先に型検査に失敗する。この区別を[入力別の期待値](../../../crates/yu-core/tests/fixtures/grouped-arrow-formals.json)
に加えた。実行系は変更していない。各例の括弧を 0、1、2 組とした全 18 通りで
`check` の標準出力が空で、`check` と `run` が同一の診断で失敗することも検査する。

[CLI の照合器](cli.py)は変更前と公開版で[出力とエラー位置](cli.txt)を比較する。
`cargo test` でビルドしたバイナリのパスを渡す。

```bash
python3 -B "$W/cli.py" "${CARGO_TARGET_DIR:-target}/debug/yuami" | cmp - "$W/cli.txt"
```

### 公開用の検査

`f4cc868e22` に採用した 2 件を載せ直し、循環テストの開始順を固定してから
下記を実行した。fmt、依存グラフ検査、ワークスペースと Wasm 向けの check が成功した。
`::syntax::` は 1,182 件成功、18 件無視。統合テスト 35 本で 2,410 件成功、1 件無視。
cli_cps の linked で 27 件、script_stats の指定範囲で 14 件が成功した。
計測後に加えた変更はテストと記録のみであり、並行して入った VM の変更は
今回の速度比較の対象外である。ワークスペース全体のテスト、Wasm 上の実行、
埋め込み配布物のビルド、Lean の再ビルドと公理監査は行っていない。

```bash
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 RUST_MIN_STACK=33554432 LC_ALL=C.UTF-8
ulimit -s 32768
cargo fmt --check
cargo xtask check-graph
cargo check --locked --workspace -j5
cargo check --locked -p yu-core --lib --target wasm32-unknown-unknown --features syntax -j5
cargo test --locked -j4 --lib -p yu-core --features syntax -- ::syntax:: --test-threads=4
cargo test --locked -j4 --features syntax -p yu-core --no-fail-fast \
  --test script_modules --test script_aliases --test script_lists --test script_arrays \
  --test script_rows --test script_methods --test script_weak --test script_poly \
  --test script_reference_annotations --test script_shape_diagnostics \
  --test script_bind --test script_order --test script_patterns --test script_apply \
  --test script_choice --test script_handlers --test script_incremental --test script_casts \
  --test cli_realms --test role_demand --test role_receiver_patterns --test union_roles \
  --test script_rule --test formal_scalar_choices --test written_product_formals \
  --test reference_member_selection --test attached_impl --test product_binding_aliases \
  --test generic_structure_field_names --test grouped_arrow_formals --test tuple_choice_bindings \
  --test script_operation_callbacks --test script_stored_arrows --test script_lexical_tagged_callbacks \
  --test structure_field_effect_names -- --test-threads=3
cargo test --locked -j4 --features syntax -p yu-core --test cli_cps -- linked:: --test-threads=2
cargo test --locked -j4 --features syntax -p yu-core --test script_stats -- stationarity:: regression:: bioc::truncated_pca --test-threads=2
```
