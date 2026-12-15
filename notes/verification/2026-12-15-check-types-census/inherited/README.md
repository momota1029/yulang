# role の高階引数と同じ受け手への where の継承

2026-12-16。[前回](../prepared/README.md) に続き、`407a244cc` と
`f2f024bf2` を検査した。以下の計測値は後者の release 版による。

## §6 の範囲と照合

[MethodCallbacks](../../../../lean/Yulang/MethodCallbacks.lean) は辞書の
method に渡す関数の潜在行を境界で変換し、入力を反変、出力と潜在行を
共変に扱う。`sound_subtype` はこの部分型の下で任意の深さの安全性を示す。
`checked_arrow` は有限の行の検査と両端の型の関係から部分型を導く。
[比較器](../../../../tools/census/MethodCallbacks.lean) は同じ親の 2 操作と
純粋な関数、捕捉の有無、署名への行の明記、直接呼び出し・部分適用・
注釈した引数からの転送を組み合わせる。[36 件](callbacks.csv) は
型表示と実行結果の一致 27 件、impl の行が上界を超えた診断の一致 9 件。
Rust の実装は callback の行が許可に収まる範囲を扱う。残りの行が
空にならない場合は現状拒否する。許可外の行をどう扱うかは未決である。

[InheritedRoles](../../../../lean/Yulang/InheritedRoles.lean) は同じ入力列で
到達できる辞書だけを追加し、循環を含む場合にも、推論結果の各具体化で
これらが解決されることを示す。Rust の対象は利用者が宣言する単項 role。
[比較器](../../../../tools/census/InheritedRoles.lean) は三つの role が作る
閉路の各辺を独立に変え、親の辞書の有無と要求の由来を変える。
[64 件](inherited.csv) は受理と実行値の一致 44 件、不足する辞書名を
含む診断の一致 20 件。すべてについて `check --types` と
`run --print-roots` の両入口を検査した。
[method の 162 件](../where/members.csv) と[関連型の 24 件](../nominal-where/nominal.csv)
も再実行して一致した。

[設計の追補](../../../design/2026-12-15-unified-inference.md) に前提を記した。
宣言から辺を抽出する段階、Rust の制約伝播と実行時の変換の証明は残る。
§6 の未完の大項目は宣言解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 件。今回完了した大項目は 0 件。

## 原文と固定集合

[Y2 原文](raw.md) と[各入力](raw.csv) の成否は前回と同じ。
Y2 の fixture 置換だけを含み、調査用の抜粋や移植を含めない。
runtime は 128 本中、型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples は 34 本中、型検査と正常実行 27 本、
標準出力一致 23 本。[現行](current.csv) の examples 47 本と playground
11 本は全件が公開型の省略なしで検査を通り、ネイティブ実行に成功した。
ブラウザと Wasm は今回未検証。

`yumark_value_model_poc.yu` は 13 行目の `handle_yumark` を通り、
次に 16 行目の `where 'backend: YumarkHandle` も通った。現在の診断は
30 行目の `where 'backend: YumarkRender`。これは `walk` のスキームを
生成できなかったときに指す位置である。切り分けでは次の本体が通った。

```yulang
our walk(backend: 'backend, node: yumark_node): [Yumark] str =
    where 'backend: YumarkRender
    case node:
        yumark_node::text value -> backend.render_text value
        _ -> "x"
```

既定の腕の前に `yumark_node::inject thunk -> "x"` を加えると失敗する。
`inject (() -> [Yumark] yumark_node)` の payload を str に置換した
比較用の入力ではこの腕も通る。再帰する enum の関数型の扱いが残っている。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件。[各失敗の理由](reasons.csv) は今回の診断位置を反映した。
型検査失敗は Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、
Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。
診断の変更は上記の Yumark 原文とコメント除去版のみ。公開型は一致した。

## 時間と検証

[前回の実装 bd77abfaa との比較](paired.csv) は両版で型検査成功の 304 件で
推論の合計が 140.97 → 140.72 ms。159 件で短縮し、合計に大きな差はない。
[基準版 301c0cfdf との比較](timing.csv) は両版で成功の 193 件で
51.35 → 44.80 ms。Linux の CPU 19 に固定し、2 プロセスを維持して
610 件を交互に測定した。入力ごとに初回を除く 3 試行の中央値を取った。
比較器の計測区間は前回との比較で 2.72 秒、基準版との比較で 2.36 秒。
Y2 と比較できる 257 件の合計は Y3 の推論 124.70 ms、実行 83.73 ms。
保存した Y2 の build_poly は 67,869.30 ms、実行は 14,746.04 ms。
言語間では測定区間が異なる。巨大な Yumark 文書の計算量は未確認。

整形、依存グラフ、workspace check、yu-core の全 feature の clippy、
yu-core と yu-playground の全 feature の 1,454 テスト、Lean CI の
実行例 13 本が成功。公理監査は Yulang の 102,322 宣言と SpecExamples の
41 宣言で通過。追加定理の依存は propext、Classical.choice、Quot.sound
の範囲内。計測は[前回の手順](../prepared/README.md) の measure.py と
report.py を用いた。追加の照合は以下で再現できる。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/MethodCallbacks.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/InheritedRoles.lean "$PWD/../target/release/yulang"
```
