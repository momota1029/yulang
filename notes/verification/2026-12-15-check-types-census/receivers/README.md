# 閉じた名義型の共有と受け手の具体化

2026-12-16。公開型の修正は `f0d1ca3c7`、循環検査は `75b4a409e`、
Lean の要求生成と照合は `761f621cf`。以下の計測は前二つの Rust を比較する。

## §6 で減らした前提

[Receivers.sound](../../../../lean/Yulang/ClosedReceivers.lean) は受け手の表を構築し、
各要求の位置から辞書の引数を生成して §6 の推論に渡す。生成した要求列が
推論結果にそのまま残ることを結論に含めた。各受け手の項が要求に含まれることを
個別に仮定する必要がなくなった。閉じた部分を共有しても、任意の代入で辞書の
受け手が一致する。条件と対象範囲は[設計文書](../../../design/2026-12-15-unified-inference.md)を参照。

大項目の完了は 0 件。宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応が残る。特に、role と受け手の位置の選択は入力で、
Rust のグラフからその表を取り出す対応は証明していない。

[新しい照合](../../../../tools/census/ClosedReceivers.lean)は閉じた部分木の左右、
共有の有無、深さ 0、1、4、7、9 を組み合わせた。[20 件](receivers.csv)で
一般化した関数と、葉およびペアを渡す二つの呼び出しの公開型全文が一致。
[既存の辞書照合 66 件](../traversal/agreement.csv)も同じ結果。release CLI を使う。

```sh
cargo build --release --locked -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
for tool in QualifiedExecution ClosedReceivers; do
  lake env lean --trust=0 -DwarningAsError=true --run "../tools/census/$tool.lean" "$PWD/../target/release/yulang"
done
```

公理監査は Yulang 101,572 宣言、SpecExamples 41 宣言。新定理は
`propext`、`Classical.choice`、`Quot.sound` のみ。Lean 実行例 13 本と
`cargo test --locked -p yu-core -p yu-playground --all-features -j4` の 1,412 件、
整形、workspace の check、依存グラフ、yu-core の
`clippy --no-deps --all-features --all-targets -- -D warnings` が成功。

## Yumark の公開型と時間

[前回](../traversal/README.md)の平衡木で 1,024、4,096 葉が `doc: …` になった。
閉じた名義型の引数の共有と、異なる閉じた節の数に比例した読み出し予算により、
128、1,024、4,096 葉の全てで `doc: () -> …` の型を葉から組み立てた期待値と全文照合できた。
同じ子を左右に使う操作を 40 回繰り返す入力では表示を打ち切った。
深さ上限は維持したため、左寄せの深い木は未解決。

循環検査では代表ごとに子の情報を一度だけ配列に置く。型の種類の衝突を検査し、
同じ子への二本の辺も別々に数える。節数 V、辺数 E に対して走査は O(V + E)、
一時領域は O(V)。この検査で子を得るためのハッシュ表の繰り返し検索を除いた。
以下は**どちらも公開型を全文取得する版**。単位は ms、中央値（最小–最大）。
検査には特殊化・命令生成・公開型取得を含む。

|葉|公開型の文字数|循環検査変更前|変更後|変更後の実行|
|---:|---:|---:|---:|---:|
|128|1,661|7.31 (7.27–7.52)|6.82 (6.82–6.97)|0.08 (0.07–0.10)|
|1,024|13,309|62.47 (56.84–65.41)|54.24 (54.00–56.96)|0.64 (0.63–0.72)|
|4,096|53,245|288.76 (287.70–308.82)|268.60 (263.84–269.58)|4.41 (4.28–4.48)|

[全試行](yumark.jsonl)の pair 3 はビルド・テスト終了後。ビルドと重なった pair 1、2
では 4,096 葉の変更前が 761.98 (526.64–1256.87)、変更後が 396.31 (323.35–744.54)
と振れた。前回の 249.54 ms では 4,096 葉の型表示が途中で止まっており、
今回の 268.60 ms から以前の処理系全体に対する高速化は主張できない。

全試行で HTML と Markdown の出力を照合。両形式で推論と特殊化がそれぞれの辺を
一度ずつ使えば、子の辞書の検索は 8(n−1) 回になる。平衡木の 32 倍の範囲で
1,016、8,184、32,760 回と一致した。一般の文書での線形時間は未確認。

Linux x86-64、i7-12700、Rust 1.100.1、release、カウンターあり。
[生成器](../cycle/yumark/scale.py)の `generate("infer", n)` を `$in/$n.yu` に書く。
各版で以下を実行。順は旧・新、新・旧、旧・新。各点で予熱 1 回、本計測 3 回。
比較 6 プロセスで合計約 16.4 秒。他に修正後の予備測定 1 プロセスと
4,096 葉の CLI のプロファイル 1 プロセスを使った。

```sh
python3 -B tools/census/inference_time/yumark_build.py "$out"
taskset -c 19 "$out/bench" 2097152 30 "$in"/{128,1024,4096}.yu
```

## 原文と固定集合

[原文](raw.csv)の[実行条件](raw.md)は Y2 の fixture 置換 27 件を含む。
runtime は 128 件中、型検査 102、正常実行 91、標準出力一致 72、負例の診断一致 24/28。
examples は 34 件中、型検査・実行 27、標準出力一致 23。前回と原文 162 件の公開型、
成否、出力一致判定は同じ。現行の全サンプルと Wasm での実行は再計測していない。

[固定 610 件](outcomes.csv)では型検査 302、実行 286。308 件の型検査失敗は
Unknown 127、InconsistentTypes 57、Unsupported 51、Syntax 45、Unhandled 5、
Arity と BeforeInitialization が各 4、ModuleLoad 3、UnknownDeriveField、
AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl が各 2、
Ambiguous と UnsatisfiedDerive が各 1。成否と診断欄は前回と全件で一致。

[交互計測](timing.csv)は[固定集合の手順](../../../../tools/census/runs.md)による。
基準版 301c0cfdf と共通で型を表示できた 193 件で、推論中央値の合計は
69.31 → 83.42 ms。103 件で増加。両言語の値がそろう 256 件で Y3 は推論
213.88 ms、実行 112.37 ms。Y2 保存値は build_poly 67,720.80 ms、実行
14,745.38 ms。区間が異なり、別ビルドも並行していたため、参考値とする。

### Y2 runtime の正常例で型検査に失敗した 9 件

[§3c.7](../../../../spec/03c-control.md#L209) は参照をそのまま受け渡し、
[§4.6](../../../../spec/04-types.md#L252) は旧 `update_effect` と `ref_update` を外した。
各原文で該当する記述を確認した。診断が仕様差を正確に説明するかは別途検討を要する。
[同名の移植版](../../../../tests/yulang/regressions/runtime) は全て型検査と実行に成功した。
原文の正常実行数には含めない。

|ファイル（拡張子 .yu）|原文が必要とする Y2 の挙動|根拠|
|---|---|---|
|do_binding_state_protocol|`with_val` が渡す値を `my &x` で局所参照に変え、継続の結果に最終値を加える|§3c.7|
|lambda_my_binder_state_protocol|`with_one` と `with_two` の値を `\my &x ->` などで参照にする|§3c.7|
|file_text_with_commit_do|`text_with` からの初期文字列を `my &text` で参照に変え、更新後の文字列を暗黙に返す|§3c.7|
|file_text_with_commit_lambda_my|`text_with` のコールバックに `\my &text ->` を使う|§3c.7|
|ref_update_local_buffer_public|`update_local_ref` で `get` と `update_effect` を指定して参照を構築する|§4.6|
|ref_str_mutating_methods_local|二つの局所参照を旧 `ref` の項目で構築し、文字列の更新に使う|§4.6|
|file_mock_public_ref_view_commit|公開する `text` の `update_effect` から `ref_update::update` を送る|§4.6|
|file_mock_text_with_function_commit|関数に渡す `r` にバッファを書き戻す旧 `update_effect` を置く|§4.6|
|file_mock_text_with_nondet_branch_buffers|分岐ごとのバッファを旧 `ref_update::update` 経由で更新する|§4.6|
