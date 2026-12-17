# 関連出力と辞書選択の照合

## 伝播だけの比較

[証明と生成元](../../../lean/Yulang/RustPacked.lean) に基づき、
同じ入力を4回の探索と1個のスタックで解く。
[測定用スクリプト](bench.py) はリポジトリのルートで
`python3 notes/verification/2026-12-18-outputs/bench.py` と実行する。
Git の blob `575329a90a` と `ce65970120` から4回の探索を取り出し、両方の実装を同じ `rustc -O` でコンパイルする。
各計測前に全頂点の4ビットが一致することを検査する。

[測定値](propagation.tsv) は 生成コードの blob `91d948f279`、
Rust 1.100.1、各条件1回予熱後に順を交替した11回の中央値。時間は伝播1回あたりの ns。
入力となる隣接リストと各頂点の4ビットは事前に作る。結果表とスタックの確保・解放は含む。
入力の構文解析、型の構築、4ビットの決定や選択後の実行にかかる時間は含まない。
最後の列は従来の時間を新しい時間で割った値で、30条件で 1.25〜5.58 だった。
1回の伝播で各辺を最大4回通る。証明した上限は計測値と独立である。

| 条件 | 構造と初期値 |
|---|---|
| cold | 鎖。全頂点が 0 |
| single | 鎖。先頭に1ビット |
| joint | 鎖。先頭に4ビット |
| split | 鎖。先頭4頂点に異なる1ビットずつ |
| fork | 鎖に 5、11 先への辺を加え、7頂点ごとにマスクを変更 |
| cycle | fork の末尾から先頭に戻る辺を追加 |

同一ビルドの単体検査 `packed_matches_paths_on_three_ports` は、3頂点の
全512有向グラフの各辺を二重にし、16通りずつの初期配置で推移閉包と比較した。
初期配置は各頂点で全16値を1回ずつ取る。全頂点の直積の列挙は行っていない。

## 辞書の入口に渡す数値

[比較用コード](binary64.rs) は以前の `ToPrimitive::to_f64` と
[生成した Rust](../../../crates/yu-core/src/interval/rational/round.rs)
を同じプロセスで呼ぶ。`cargo fetch --locked` 済みの作業ツリーのルートで
`sh notes/verification/2026-12-18-outputs/bench-binary64.sh` を実行する。
生成コードの blob `974ecf8af1` の[記録](binary64.tsv) は各条件128個の構築済みの値を対象にした。
有理数は測定前に既約にするため、見出しのビット数は生成時の目安である。
先に全ビットを比較し、予熱後に実行順を交替した13回の中央値を1回あたりの ns で示す。
ビルド、型推論、分数の約分、入出力の時間は含まない。

整数の変換は53ビットまで丸めが不要である。64ビットまでの残りは一語から直接
捨てるビットを読む。さらに大きな数では上位二語と末尾のゼロの個数を使う。
[上位二語を使える証明](../../../lean/Yulang/Binary64Integer.lean)
は下位にゼロでないビットがどれだけ離れていても適用できる。
測定した整数15条件で時間比は 1.29〜29.57、有理数11条件で 1.18〜13.97。
どちらも最大は桁数で無限大と確定する場合であり、一般の速度向上率を表さない。
63ビットの整数は 4.14 ns から 2.35 ns、100ビットは 9.57 ns から 5.08 ns になった。

`./lean/check-binary64.sh` は生成物の一致、ちょうど中間となる値、
遠く離れた下位の1ビット、負のゼロ、非正規数、指数境界と無限大を検査する。
測定とは別に Rust が出した符号・絶対値・分母・結果ビットを Lean カーネルで照合し、
72件を受理、各結果の最下位ビットだけを反転した72件を拒否した。
[check_iff](../../../lean/Yulang/Binary64Replay.lean) は全ての観測を扱うが、
コンパイル済み Rust との照合自体はこの標本の範囲である。

## 依存グラフ全体の比較

[bench-graph.sh](bench-graph.sh) は以前の Rust （blob `7a0ce1ec2c`）と
[現在の四つの走査](../../../lean/DEPENDENCIES.md) を同じバイナリで比べる。
本体 `2220d1783d`、転置 `4ae076b74c`、終了順 `9d69e24244`、収集 `0f45cad35a`、公開判定 `48f924f315`。
[測定コード](partition.rs) は成分番号、各成分の頂点の順序、一般化できるかの一致を先に検査する。
`taskset -c 10 notes/verification/2026-12-18-outputs/bench-graph.sh` で
[24条件](partition.tsv) を調べた。各条件で測定順を交替して11回の中央値を記録した。
単位は1回あたりの ns。データの生成を除き、結果の確保と解放を含む。
元の処理も線形であり、時間比は 0.958〜1.391、比の中央値は 1.040。
連鎖や一つの頂点から広がる形では少し遅い条件もある。

## 保証の範囲と回帰（2026-12-18）

[入口の定理](../../../lean/ASSURANCE.md) と [実装への接続](../../../lean/DISPATCH.md) を参照。
対象の `crates/yu-core` は Git tree `986a00d6a480531c25699007940057f1d2e672d3`。
release CLI の SHA256 は `892ba7bed8d7f3da3674ace6d5b612ac87e97c2a3bab6d05d35c1d4c42e97884`。

- `lake build --wfail`、`lake env lean --trust=0 Audit.lean` と Lean CI の実行例が成功。
  Yulang の宣言 128,034 件と SpecExamples の 41 件が許可した公理の検査に通った。
  直前の `552ab81478` から追加したモジュールで 1,300 個の定理を個別にも確認した。
  40 件は公理を使わず、残りは `propext`、`Quot.sound`、`Classical.choice` の範囲。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked` が成功。
  `cargo test --config profile.test.package.yu-syntax.opt-level=1 --locked -p yu-core --all-features --lib --tests`
  で 1,891 件成功、12 件無視、失敗なし。Playground の Wasm 11 例、ブラウザ 26 例も成功。
- [条件による経路の違い](../2026-12-17-conditional-rows.py) は 144 ファイル、2,812 呼び出しで公開型と値の差なし。
  [再開](../2026-12-18-resumptions/run.py) は再帰版と有限展開の 592 組で差なし。
  [深い呼び出し](../2026-12-17-deep-callbacks.py) 534 件、[境界の交差](../2026-12-17-callback-crossings.py) 220 件、
  [格納](../2026-12-17-callback-carriers.py) 130 件も成功。
  [符号付きの経路](../2026-12-17-signed-callbacks.py) 599 件で実際の要求が上界を超えた例はなく、
  228 件で上界の方が広い。§10.5 の継続の行や、既定値が入力を使い得ることは維持した。

| `lean/check-*.sh` | Rust から取り出した観測 | 拒否を確認した改変 |
|---|---|---|
| `source` | 15 定義、公開型 9 問。生の到達集合と公開型の包含を区別 | 観測 14、制約 7 |
| `graph` | 7 分割、メソッドによる 2 回の更新 | 10 |
| `outputs` | 関連出力 58 | 33 |
| `stored` | 格納 45、分割 8、field 9 | 175 |
| `dispatch` | 選択 135、未解決の境界 5、伝播列 57（うち 21 で転送あり） | 順に 5、10、5 |
| `binary64` | 数値変換 72 | 72 |
| `visibility` | 捕捉の判断 1,743 | 通常の回帰と生成コードの一致を検査 |

辞書の調査用に作った 948 入力では、`8856c0ac75` で `read: () -> int` と出て
`int` の辞書側の `42` が返るものが 147 件、`true` が返るものが 10 件あった。
この 157 件のうち、今回 `99` を返すものが 100 件、`InconsistentTypes` が 57 件。
そのすべてが妥当な拒否かは未確認である。調査用の一時入力は固定集合に加えず、
[型に応じた辞書](../../../crates/yu-core/tests/script_rows/prerequisites/representations.rs) と
[格納後の具体化](../../../crates/yu-core/tests/script_rows/prerequisites/stored_slots.rs) などの回帰に代表例を残した。

## 固定集合と時間

[原文での測り方](../../../tools/census/raw_runs.md) と [固定入力](../../../tools/census/runs.md) に従った。
`8856c0ac75` と比較して固定 610 件の判定と型、原文の判定・実行成否・標準出力一致の有無はすべて同じ。

| 原文 | 型検査成功 | 正常実行 | 標準出力一致 | 負例の診断一致 |
|---|---:|---:|---:|---:|
| runtime 128 | 102 | 91 | 72 | 24 / 28 |
| うち Y2 の fixture が必要な 27 | 27 | 25 | 22 | 2 / 2 |
| examples 34 | 29 | 29 | 25 | 該当なし |

固定 610 件は成功 312、公開型の欠落 0、失敗 298。内訳は `Unknown` 128、`InconsistentTypes` 57、
`Syntax` 43、`Unsupported` 38、`UnboundRoleRow` 8、`Arity` と `BeforeInitialization` が各 4、
`Unhandled` 3、`UnknownDeriveField`、`AmbiguousImpl`、`NonExhaustiveCase`、
`UnresolvedMethod`、`MissingImpl` が各 2、`Ambiguous`、`UnsatisfiedDerive`、`ModuleLoad` が各 1。

[推論時間の計測](../../../tools/census/inference_time/) では、`301c0cfdf` と今回の両方で型が得られた
193 入力について合計 57.725 ms と 52.615 ms。今回成功した 312 件を合わせると推論 178.144 ms。
Y2 にも記録があり今回正常実行した 264 件では、Y3 の推論 159.017 ms、実行 86.324 ms、
[以前の Y2 の測定](../2026-12-15-check-types-census/dictionary-products/outcomes.csv) で
`build_poly` 74,224.4 ms、`execute` 14,757.864 ms。工程と測定環境の差があり、同一処理の速度比には使わない。
