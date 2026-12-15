# 値の再公開と前方参照

2026-12-16。[前回](../reference-read/README.md) に続き、`966fbe322` を検査した。

## §6 と Rust の対応

[§2.4](../../../../spec/02-declarations.md) の `our x` を `pub use a::x as y` で
再公開した場合、外の band から見えるのは `y` だけである。同じ宣言を同じ名前で
再公開したときは、最も広い可視性を使う。元の宣言の初期化と一般化は一度だけ行う。
[回帰テスト](../../../../crates/yu-core/tests/script_reexports.rs) は取り込み順、
循環する glob、除外、非公開の由来、別名の多相利用と初期化の回数を検査する。

暗黙の prelude よりも同じスコープの関数宣言を優先するため、`any 41` の後に
`my any x=x+1` がある場合は、無関係な module の有無にかかわらず 42 になる。
[ライブラリ内の名前の検査](../../../../crates/yu-core/tests/script_methods.rs) では、
自作の `each` より前に標準の関数を呼ぶ箇所を `std::control::nondet::each` と明示した。
出力は従来どおりで、同じ位置で無修飾の関数にリストを渡すと型エラーになる。

[Reexports.sound](../../../../lean/Yulang/Reexports.lean) と
[OpenedNames.sound](../../../../lean/Yulang/OpenedNames.lean) は
[§6 追補](../../../design/2026-12-15-unified-inference.md) の条件の下で
名前解決から `SafePrefix` までを扱う。両者の依存は propext、Classical.choice、
Quot.sound。候補の収集、非公開の由来の除外、依存順、循環する glob の実装との
対応が前提に残る。宣言の解決、一般の role 辞書、一般の payload、
Rust の伝播とスキームの対応の 4 項目は未完了。今回消えた項目はない。

[照合器](../../../../tools/census/Reexports.lean) は整数値と恒等関数について、
再公開の経路、可視性、参照位置、重複を変える。[102 件](aliases.csv) のうち
正常例 96 件では Lean で解決・実行した結果と CLI の根の値を照合した。
公開型の名前・順序・型は期待文字列と照合し、別の band に渡す値の一覧は
Lean の可視性判定と [Rust の API](../../../../tools/census/external_values.rs) を照合した。
負例 6 件では Lean の拒否と CLI の診断を照合した。新たな band の読み込みや
任意の入力での公開スキームの一致は検査していない。

```bash
cargo build --locked --release -p yu-core --features syntax --bin yulang
probe=$(mktemp)
dirs=()
for dir in target/release/deps target/release/build/*/*/out; do
  dirs+=(-L "dependency=$dir")
done
rustc --edition=2024 -O "${dirs[@]}" \
  --extern yu_core="$(find target/release -name 'libyu_core-*.rlib' | head -1)" \
  tools/census/external_values.rs -o "$probe"
cd lean
lake build --wfail
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run ../tools/census/Reexports.lean \
  "$PWD/../target/release/yulang" "$probe"
```

`lake build --wfail` は 1,552 件、公理監査は Yulang 103,087 宣言と
SpecExamples 41 宣言、Lean CI の実行例は 13 本が通過した。
`cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --locked --workspace`、
yu-core の全ターゲット・全機能の Clippy（警告を拒否）、
yu-core と yu-playground の全機能のテスト 1,486 件が通過した。

## 互換性

[原文](raw.md) は Y2 ハーネスの置換を含む。[runtime](raw.csv) は型検査 102/128、
正常終了 91/128、標準出力一致 72/128、負例の診断一致 24/28。
examples は型検査・正常終了 28/34、標準出力一致 24/34。
[現行の examples と playground](../module-paths/current.csv) は 58 本全てで
型の省略なく型検査とネイティブ実行に成功した。

[固定 610 件](outcomes.csv) の型検査失敗は 304 件から 303 件に減り、
実行失敗 16 件、成功 291 件となった。`spec/02-declarations__L198.yu` の
`std::data::list::map` の再公開が通った。`my_use_reexport_closure.yu` は
4 行目の `Unsupported(UseDeclaration)` から 7 行目の `Unknown("hidden")` に変わり、
所有者の外から非公開の値を再公開しようとした箇所を拒否した。
従来通っていた入力の判定・公開型に差はなく、原文の標準出力の差は時計を使う 3 本だけだった。

[失敗 319 件の理由](reasons.csv) のうち、型検査失敗の内訳は Unknown 126、
InconsistentTypes 57、Syntax 45、Unsupported 41、UnboundRoleRow 8、Unhandled 5、
Arity と BeforeInitialization 各 4、UnknownDeriveField、AmbiguousImpl、
NonExhaustiveCase、UnresolvedMethod、MissingImpl 各 2、
Ambiguous、UnsatisfiedDerive、ModuleLoad 各 1。

## 時間

Linux の CPU 19 で順番を交替し、初回を除く 3 回の中央値を合計した。
[基準版との比較](timing.csv) は双方が型を省略せず検査できた 193 件で
`301c0cfdf` 89.675 ms、今回 77.205 ms。
[直前の実装との比較](paired.csv) は共通の 306 件で `024cc2a2e` 175.241 ms、
今回 173.476 ms（−1.0%）。この 306 件の呼び出し数と制約数は一致した。
計測間の揺れがあるため、この差だけでは高速化したと判断できない。
Y2 の保存結果と対応する 260 件では Y3 の推論 211.90 ms、実行 165.69 ms、
Y2 の build_poly 68,210.90 ms、実行 14,747.76 ms。Y2 と Y3 は計測区間が異なる。
