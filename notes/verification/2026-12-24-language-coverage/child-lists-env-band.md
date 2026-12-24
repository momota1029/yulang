# 再帰データの列、環境変数、明示した band の先頭

2026-12-24。Linux x86_64、検査対象は `89f62805e9`。三つの変更を重ねた構成で検査した。

## 列を作り直す再帰

[子の列](../../../crates/yu-core/tests/script_rows/gathered.rs) の入力には
型引数を持つ木、再帰する名前付き構造体、JSON の配列とオブジェクトを用いた。
`.map` と `.fold` で子を足すときに、共有している構成子の表と列の区間を渡す。
空なら要素を読まず、部分列を連結するときは切り出した範囲の順序、
重複したキー、数の字面を保つ。継続を捕捉するときは配列と両端の位置を
それぞれ保存する。二度再開して得た二つの配列と元の配列を別々に検査した。
`case` の外の構成子を決めた後も、内側の短い名前で指した構成子が
一致しなければ後の腕に進む。

[実行時の検査](../../../crates/yu-core/src/recursive/branch/vm/handlers/closure/children/tests.rs)
では左右それぞれから 32,768 回連結した列、区間の境界、要素へのアクセス、
破棄を検査した。共有して倍々に伸ばした列では、要素を全て展開せずに長さの上限も調べた。
[RecursiveProducts](../../../lean/Yulang/RecursiveProducts.lean) の
`leftPart`、`rightPart`、`selected`、`gather` は計算済みの値の順と
切り出しを扱う。実行時の所有権管理や評価器との対応は対象外である。
通常の `result` を要素にする `.map` には別途、分岐ごとの格納方法が必要になる。

## 環境変数

[公開関数](../../../lib/std/io/env.yu) の
`std::io::env::get` は `str -> [env, std::io::env::env_err] opt str`。
[実行例](../../../crates/yu-core/tests/script_env.rs) では同じ原稿を
異なる環境で起動し、値の変更、空文字列、未定義を区別した。
Unix で UTF-8 に変換できない値は内容を出さずに捕捉できる。
ハンドラーの応答の型、異なる二つの応答での再開、未対応ホストと
プレビューが環境変数を読まないことを検査した。
[NativeRequests](../../../lean/Yulang/NativeRequests.lean) は操作の選択を扱う。
行入力、順序、上限の補題は抽象的な入力を仮定する。
ここで公開したホスト操作は環境変数の取得だけである。Windows では未実行。

## ファイル内からの名前解決

[§2.6](../../../spec/02-declarations.md) の `band::` が持つ起点を
[モジュールの検査](../../../crates/yu-core/tests/script_modules/band.rs) で比較した。
同名の近いモジュールとルートの値が違う例で、別名、列挙、一括、再公開を検査した。
別ファイルからもルートの 42 と近い 99 を区別した。指定先がない場合と非公開の
場合は近い名前に解決し直さない。[BandImports](../../../lean/Yulang/BandImports.lean)
では起点と検索表を仮定する。ファイルの探索、`realm/` と外部パッケージの導入は対象外。

## 検査

- 既定スタックの `cargo test --locked -p yu-core --features syntax` で、
  `script_modules`、`script_reexports`、`script_incremental`、`cli_cps`、
  `cli_input`、`script_env`、`script_process`、`cli_tcp`、`script_rows`、
  `script_patterns`、`script_errors`、`script_handlers` は計 1,281 件成功、1 件除外。
- `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
  `yu-core` の既定機能を外した検査、Playground の Wasm 検査、LS と Playground の
  22 件、構文ラベルの 1 件が成功した。
- `lake build --wfail`（2,714 ジョブ）、`lake env lean --trust=0 Audit.lean` と
  実行例 24 本が成功した。監査に `sorryAx` はなく、追加した補題は
  `propext` と `Quot.sound` 以外の公理を使わなかった。
- `syntax,pdf,jit,cps-experiment` で 4,321 件成功、36 件が既定の除外。
  フォントを使う別実行では 22 件が成功した。このうち重なる対象は合算しない。
