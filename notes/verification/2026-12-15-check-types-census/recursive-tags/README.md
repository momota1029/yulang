# 再帰する構成子の走査と関数 field の捕捉許可

2026-12-16。[前回](../stored-lists/README.md) に続き、`24074aca7` を検査した。

## §6 の範囲

[RecursiveTags.sound](../../../../lean/Yulang/RecursiveTags.lean) は宣言を解決済みの
構成子の列と、それらを左右に持つ木を扱う。各要素の推論の成功と同じ代入での
具体化、宣言と環境の妥当性、各タグの腕の検査を前提に、任意の深さまでの走査で
得る値の型と要求の上界を示す。`indexed` は区間内の添字で配列を引いたとき、
切り出した列の対応する位置と同じ値が得られ、要素型が保たれることを示す。
[ArmState.reinstalled](../../../../lean/Yulang/ArmState.lean) はラベルを解決した積を
スロットから復元し、再設置した腕で使用する場合を扱う。

[DeclaredFields.typed](../../../../lean/Yulang/DeclaredFields.lean) は格納した関数を
呼び出すときの要求に許可を適用し、実際の潜在行を変換した上界を保つ。
`two_crossings` は前の境界で保護された要求が次の許可で見えるようには
ならないことを示す。[§5.4](../../../../spec/05-effects.md) に宣言上の規則を追記した。
[設計の追補](../../../design/2026-12-15-unified-inference.md) に各証明の仮定を記した。
枝の結果を加工する任意の再帰関数、Rust のタグ表と退避領域の表現、
宣言から許可を取り出す部分は未証明である。大項目は宣言解決、一般の role 辞書、
一般の payload、Rust の伝播とスキームの対応の 4 件が残る。今回完了した大項目は 0 件。

[木の比較](../../../../tools/census/RecursiveTags.lean) は推論済みの腕で得た葉の順序と、
相互再帰する関数の公開型・実行結果を[36 件](recursive.csv)で照合した。
[許可の比較](../../../../tools/census/DeclaredFields.lean) では Lean の `cross` を
実行して捕捉先を求め、CLI の実行結果と照合した。公開型は記載した期待値を使う。
[3 件](fields.csv)のうち、直接渡した enum と struct は内側の 1、先に保護された
関数を残りの行も持てる struct に格納した例は外側の 2。前回までの比較 338 件も
再度一致した。個々の比較は全入力に対する同値性を保証しない。

## Y2 原文と固定集合

[原文](raw.md)と[入力別の結果](raw.csv)は Y2 が行った fixture 置換を含む。
runtime は 128 本中、型検査 102 本、正常実行 91 本、標準出力一致 72 本、
負例の診断一致 24/28 本。examples は 34 本中、型検査と正常実行 27 本、
標準出力一致 23 本。[現行](current.csv)の examples 47 本と playground 11 本は
全件で公開型の省略がなく、型検査とネイティブ実行が成功した。
今回はブラウザと Wasm を未検証。

`yumark_value_model_poc.yu` の原文は `walk` の where で Unsupported(WhereClause)。
`std::data::list::view_raw [1]` は単独でも Unknown。切り分けのために
`join_parts` と `render_children` の二つの case だけを以下に替え、入力の木を
二つの backend に渡した。HTML と Markdown の生成、注入の発火順、改行を含む
`run --print-roots` の標準出力全 387 バイトが Y2 原文の保存結果と一致した。
出力の SHA256 は `f6bc12ae4c1e844cecd60319362e5363429051d0a217624107ceaad5e334efc7`。
この変更版は上の集計から除外した。

```yulang
my join_parts(parts: list str): str = case parts:
    [] -> ""
    [part, ..rest] -> part + join_parts rest

my render_children(backend: 'backend, children: list yumark_node): [Yumark] list str =
    where 'backend: YumarkRender
    case children:
        [] -> []
        [child, ..rest] -> [walk backend child] + render_children backend rest
```

[固定 610 件](outcomes.csv)は型検査失敗 306 件、実行失敗 16 件、
正常実行 288 件で前回と同数。公開型と診断分類にも差はない。実行結果の差は
時計を読む 3 例とコメント除去版の計 6 件。[失敗理由](reasons.csv)は 322 件を
記録し、上記の Yumark の原文とコメント除去版を更新した。型検査失敗の内訳は
Unknown 125、InconsistentTypes 57、Unsupported 51、Syntax 45、Unhandled 5、
Arity と BeforeInitialization 各 4、ModuleLoad 3、UnknownDeriveField、
AmbiguousImpl、NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous と UnsatisfiedDerive 各 1。

## 再帰時の保存量と計測

[再帰呼び出し](../../../../crates/yu-core/src/effect/nominal/syntax/script/effects/tail.rs)
のたびに VM が保存して初期化する範囲から、初回に木を構築したスロットを外した。
リストの残りは不変の配列への参照と両端の位置で渡す。子が 3 個と 64 個の
入力で、合計値と全ての再帰フレームの保存幅を[検査](../../../../crates/yu-core/src/effect/nominal/syntax/script/tree_tests.rs)
した。合計は 3 と 2016、保存幅の列は一致した。これによりこの走査では、
子の数に比例する入力領域を再帰のたびに保存する費用を避けた。初回の組み立て、
異なる関数の格納箇所ごとの分岐、結果の連結などには別途費用がかかる。
巨大な文書の全体が線形時間で動くかは未確認。

[前回の実装 c7b80d3da との比較](paired.csv)で、共通して型検査を通る 304 件の
推論時間の合計は 162.370 → 163.411 ms（+0.64%）。155 件で短縮し、入力ごとの
時間比の中央値は 0.993。最大の増加は `str_small_scanner_dispatch.yu` の
2.040 → 2.461 ms で、両版の標本の範囲には重なりがある。
[同じ生成方法](../stored-arrows/README.md)で `node::text "part"` を 256 個
並べた[文書](doc.csv)は 0.814 ms（0.737–0.841）から 0.797 ms（0.787–0.835）。
require と flow の回数はともに 257 と 769。どちらの比較でも推論速度の
明確な改善は確認できない。

[基準版 301c0cfdf との比較](timing.csv)は共通成功 193 件で推論合計
57.71 → 49.66 ms。保存した Y2 の測定と対応する 257 件の合計は Y3 の推論
137.76 ms、実行 86.03 ms。Y2 の build_poly は 67,869.30 ms、実行は
14,746.04 ms。言語間で計測区間が異なる。

[計測手順](../prepared/README.md)に従い、Linux、CPU 19 固定の release 版を使った。
推論は各比較で 2 プロセスを維持し、入力ごとに順番を交替した。初回を除く
3 回の中央値を採用し、各標本も CSV に残した。計 6 プロセスで基準版との比較
2.65 秒、前回との比較 3.14 秒、文書 0.03 秒。別途、固定集合の実行は
`runtime.py` で成功例を各 3 回実行し、中央値を記録した。

## 検証

`cargo fmt --all --check`、`cargo xtask check-graph`、workspace check、
yu-core の全 feature の clippy、yu-core と yu-playground の全 feature の
1,469 テスト、Lean CI の実行例 13 本が成功した。公理監査は Yulang 102,568 宣言、
SpecExamples 41 宣言で通過。`RecursiveTags.indexed`、`storage`、`sound` と
`ArmState.reinstalled` は propext、Classical.choice、Quot.sound、
`ArmState.restore` と `DeclaredFields.typed` は propext、
`DeclaredFields.two_crossings` は propext、Quot.sound に依存する。

```sh
cargo build --locked --release -p yu-core --features syntax --bin yulang
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
for name in RecursiveTags DeclaredFields
do
  lake env lean --trust=0 -DwarningAsError=true --run "../tools/census/$name.lean" "$PWD/../target/release/yulang"
done
```
