# 同じ enum の構成子を含むリストの検査と分割

2026-12-16。[前回](../stored-arrows/README.md) に続き、`c7b80d3da` を検査した。

## §6 の範囲

[StoredLists.sound](../../../../lean/Yulang/StoredLists.lean) は一つの宣言に
属する構成子の列を扱う。各要素を作る式の推論の成功と、同じ代入での
具体化から、実行して得る全要素がタグごとの型を満たすことを導く。
`split` は前後の固定部分を取り出した後の順序と要素型を、`selected` は
取り出した値で検査済みの腕を実行したときの任意の深さの安全性を扱う。
[設計の追補](../../../design/2026-12-15-unified-inference.md) に仮定を記した。
宣言とレイアウトの解決、再帰するデータ型全体の表現や Rust での腕の選択は
範囲外である。§6 の未完の大項目は宣言解決、一般の role 辞書、一般の
payload、Rust の伝播とスキームの対応の 4 件。大項目の完了は今回 0 件。

[有限比較](../../../../tools/census/StoredLists.lean) は長さ 0～6 の列で
`[first, ..rest, last]` の残りを返す関数を使用した。要素が足りない
2 腕では空リストを返す。[28 件](stored.csv) のうち正常 7 件は公開型と
実行結果を照合した。別宣言の同名構成子を各位置に入れた 21 件は呼び出しを
未使用関数に置き、型検査と実行の両入口で InconsistentTypes を確認した。
この比較は所有者の一致条件と `ListCases.cut` を使う。Rust の推論全体の
同値性を示すものではない。前回までの比較 310 件も再度一致した。

## Y2 原文と固定集合

[原文](raw.md) と[入力別の結果](raw.csv) は Y2 の実行時の fixture 置換を含む。
runtime は 128 本中、型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples は 34 本中、型検査と正常実行 27 本、
標準出力一致 23 本。[現行](current.csv) の examples 47 本と playground
11 本は全件が公開型の省略なしで型検査を通り、ネイティブで実行できた。
今回はブラウザと Wasm を未検証。

`yumark_value_model_poc.yu` の原文は 30 行目で Unsupported(WhereClause)。
`std::data::list::view_raw [1]` 単独では Unknown のままである。
前回同様、切り分け用に `join_parts` と `render_children` だけを空リストと
先頭・残りのパターンに替えると、今回 `list yumark_node` の受け渡しを通過した。
次の停止点は `[walk backend child]` の `child` で Unsupported(MlArgument)。
[recursive_body](../../../../crates/yu-core/src/effect/nominal/syntax/script/effects/tail.rs)
の再入時に `frame.transferable` が偽だった。現在の引数の移送処理は構成子と
その中のリストを扱えない。この切り分け用の変更は原文の実行数に含めない。

[固定 610 件](outcomes.csv) は型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件。前回と型表示、診断分類、成否は同じである。実行結果が
変動したのは時計を読む 3 例とそのコメント除去版。[失敗の理由](reasons.csv)
では上記の Yumark の原文とコメント除去版の説明を更新した。
型検査失敗の内訳は Unknown 125、InconsistentTypes 57、Unsupported 51、
Syntax 45、Unhandled 5、Arity と BeforeInitialization 各 4、ModuleLoad 3、
UnknownDeriveField、AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、
MissingImpl 各 2、Ambiguous と UnsatisfiedDerive 各 1。

## 推論時間と分割のコスト

構造の制約を伝えるとき、各到達点に最初の供給元を保存し、異なる供給元が
合流したときだけ追加の組をハッシュ表に入れる。リストの要求が存在しない
場合はリストの供給元からの探索を省く。構成子を持つリストでは宣言の初回の
照合は要素数に比例し、照合済みの列から残りを取得する処理は配列と範囲を
共有するので定数時間となる。後で保護や格納位置を書き換える場合は共有中の
範囲を複製することがある。全体の処理時間にはこれら以外のコストも含まれる。

[前回の実装 c5861ade5 との比較](paired.csv) は両方で型検査成功の 304 件で
推論時間の合計が 145.066 → 145.635 ms（+0.39%）。155 件で短縮した。
入力ごとの時間比の中央値は 0.995。全体の短縮は確認できない。増加幅の
上位にはファイルを扱う例があり、`file_text_unscoped_handler_discharge.yu`
は 2.851 → 3.226 ms で、両版の標本範囲に重なりがない。原因は未特定。

[前回と同じ方法](../stored-arrows/README.md) で生成した
`node::text "part"` 256 個の[文書](doc.csv) では推論時間が
0.680 ms（範囲 0.665–0.752）から 0.645 ms（0.630–0.658）に約 5.2% 短縮した。
公開型は両版で `doc: () -> list (node)`。計測器の require と flow の回数も
両版で 257 と 769。この一つのサイズから巨大文書の計算量や実行時間の
改善は判断できない。

[基準版 301c0cfdf との比較](timing.csv) は両版で成功の 193 件で
57.58 → 50.36 ms。保存した Y2 の計測と対応する 257 件の合計は Y3 の
推論 142.33 ms、実行 81.37 ms。Y2 の build_poly は 67,869.30 ms、
実行は 14,746.04 ms。言語間の測定区間は異なる。

Linux の CPU 19 に固定した release 版で、各比較につき 2 プロセスを
維持し、入力ごとに実行順を交替した。初回を除く 3 回の中央値を採用した。
計測区間は前回との比較 2.81 秒、基準版との比較 2.67 秒、文書 0.03 秒。
推論時間の計測は計 6 プロセスで行った。

## 検証

`cargo fmt --all --check`、`cargo xtask check-graph`、workspace check、
yu-core 全 feature の clippy、yu-core と yu-playground 全 feature の
1,461 テスト、Lean CI の実行例 13 本が成功した。初回の playground の
doctest は別ビルドと重なり依存ファイルを見つけられず停止したため、
最終版で検査一式を通し直した。公理監査は Yulang 102,440 宣言、
SpecExamples 41 宣言で通過。`StoredLists.sound` と `selected` の公理は
propext、Classical.choice、Quot.sound。`split` は propext、Quot.sound。
固定入力の検査と時間は[計測手順](../prepared/README.md)に従う。
追加の照合は以下で実行できる。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/StoredLists.lean "$PWD/../target/release/yulang"
```
