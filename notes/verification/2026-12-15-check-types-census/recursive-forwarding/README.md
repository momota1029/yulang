# 再帰中の要求の転送とメソッドの自由変数（2026-12-16）

対象は `47c36ec5f` と `727ed9a94`。核の定義と適用範囲は
[§6 追補](../../../design/2026-12-15-unified-inference.md) にある。

## 回帰と核の照合

Y2 の adversarial corpus の `02_repeated_callback_hygiene.yu` をそのまま実行し、
外側の handler が 6 回の要求を捕捉することを確認した。再帰中に追加された
handler から要求が隠れていても、呼び出し元に見える要求はそこまで転送する。
内側で捕捉を許可した場合は 0 回。外側からも隠した場合、操作が異なる場合、
再開後の要求を扱わない場合は未処理の要求が残る。

[再帰の照合器](../../../../tools/census/RecursiveForwarding.lean) で深さ 6 通り、
内側の handler が 1 層と 2 層、捕捉許可の有無を組み合わせた。
[24 件](callbacks.csv) 全てで Lean の計算と release CLI の観測回数が一致した。
[積の照合器](../../../../tools/census/ProductOperations.lean) でも
[従来の 20 件](../product-operations/products.csv) が一致した。
さらに Lean 内で 12 件を検査し、操作の追加でメソッドの自由変数の参照先が
変わらないこと、未束縛の変数は拒否し、積の送信と再開ができることを確認した。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/ProductOperations.lean "$PWD/../target/release/yulang"
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/RecursiveForwarding.lean "$PWD/../target/release/yulang"
```

Lean のビルド、実行例 13 本、公理監査（Yulang 104,324 宣言、SpecExamples 41 宣言）が成功。
`RecursiveForwarding.support` は `propext` と `Quot.sound` に依存し、
`sound` と `products` はさらに `Classical.choice` を使う。
転送の一致は、戻り腕が恒等で各層で結果行の要求を捕捉しないときに示した。
§6 の未対応は宣言の解決、一般の role 辞書、一般の payload、Rust の伝播と
スキームの対応の 4 項目のまま。今回の照合では Rust が生成する再帰の辺や
handler の番号と Lean の重みの対応を一般に証明していない。

## 実行と時間

`cargo fmt --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
`cargo clippy -p yu-core --locked --all-features --no-deps --tests -- -D warnings`、
`cargo test --locked --all-features -p yu-core -p yu-playground`（1,515 件）、
census の Python テスト 8 件が成功。

[Y2 原文](raw.md) の runtime は 128 件中、型検査 102、正常終了 91、標準出力一致 72、
負例の診断一致 24/28。examples は 34 件中、型検査と正常終了 29、標準出力一致 25。
[測定結果](raw.csv) と [差分 41 件の内訳](differences.md) を照合した。
[現行の examples と playground](current.csv) は 58 件全て型検査と実行に成功し、公開型の欠落なし。

[固定 610 件](outcomes.csv) は正常終了 295、型検査失敗 299（Unknown 126、
InconsistentTypes 57、Syntax 45、Unsupported 39、その他 32）、実行失敗 16。
[失敗 315 件の理由](reasons.csv) を記録した。直前から改善した 2 件は冒頭の
再帰の例の原文とコメント除去版で、runtime 128 件には含まれない。
ほかの入力の公開型と診断は変わらず、実行結果が変わったのは実時計を使う 3 件のみ。

CPU 19 で入力ごとの中央値を合計した。[直前の Rust 版](paired.csv) `b1910258d` と
共通で型検査に通る 309 件は推論 159.643 → 159.495 ms、両方で拒否した 299 件は
67.557 → 67.930 ms。[基準版](timing.csv) `301c0cfdf` と共通で型検査に通る 193 件は
58.365 → 51.358 ms。Y2 の保存値があり正常終了した 264 件は Y3 の推論 147.585 ms、
実行 82.457 ms、Y2 の build_poly 74,224.400 ms、実行 14,757.864 ms。計測区間は異なる。
