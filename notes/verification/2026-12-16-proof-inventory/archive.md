# 旧証明の退避前後の照合

2026-12-16。基準は `972ef645e`、退避のみの変更は `ea80ee203`。
[退避前の調査](README.md)に対して実際に移した範囲を記す。
[取り出し方](../../../lean/ARCHIVE.md) に従うと当時の依存先もまとめて再現できる。

## ファイルと import

退避元の `lean/` 14,286 ファイルを別のディレクトリに展開し、全ファイルの Git blob ID を
元の tree と照合した。次のコマンドで移したファイルの一覧と SHA-256 を再現できる。

```sh
git diff --no-renames --name-only --diff-filter=D 972ef645e ea80ee203 -- lean > paths.txt
wc -l paths.txt
sha256sum paths.txt
```

11,784 パス。SHA-256 は `98f3073de67f0c6df700d11c74cf91248b347b1c19056797a005d4584a50d16b`。
残したファイルには 2 つの変更がある。

1. `Yulang.lean` の import は退避したモジュールと重複を除いた元の列に一致する。
2. `Audit.lean` の import も同じ方法で照合した。`#print axioms` は退避前の宣言表で
   定義元を引き、退避分を除いた元の列と照合した。許可公理を検査する 2 つの
   `run_cmd` はバイト単位で一致した。

それ以外の残存ファイルはバイト単位で一致した。特に `Fresh/`、Lake の設定、
定理の本文に変更はない。旧サイクル専用の `tools/verify-lean.sh` は
削除と監査の差し替えを拒否するため、今回の退避の検証には使っていない。

[調査時の一覧](modules.csv) の `outside=1` 9,308 本のうち 8,349 本を退避した。
`outside=0` の 543 本、[仕様の参照候補](spec.csv) の重複を除いた 243 本は全て残る。
[統合設計](../../design/2026-12-15-unified-inference.md)、仕様、Lean の解説にある
名前空間や定理名も調べ、識別できた定義元と import 先を残した。
調査範囲外の外部利用者が `import Yulang` を通して退避した宣言を利用している場合は
旧版が必要になる。

旧メモの相対リンクは 61 ファイル 304 か所を同じコミットの URL に変更した。
リンク先は Git の保存内容で照合した。Web サイトの動作は検査していない。

## 検証方法

`LEAN_PATH` に退避前の成果物を混ぜず、空のビルド先で検証した。
`tools/Reach.lean` の出力は、[退避前と同じ手順](README.md)で
`Yulang.UnifiedInference.RecursiveExecution.sound` だけを起点に作る。

```sh
(cd lean && LEAN_NUM_THREADS=8 lake --no-cache build --wfail)
(cd lean && lake env lean --trust=0 Audit.lean)
(cd lean && lake env lean --trust=0 -DwarningAsError=true ../tools/AxiomGate.lean)
LEAN_NUM_THREADS=5 sh lean/Fresh/check.sh --jit
```

既定ビルドは 1,516 ジョブが成功した。全宣言の許可公理の監査は
`Audit.lean` が Yulang 101,039 宣言と SpecExamples 41 宣言、
`AxiomGate.lean` が読み込んだ非システム宣言 101,632 件で成功した。
両者の import と対象モジュールは異なる。退避前の同じ tree に対する監査ログから
10,306 件の名前を照合し、残った 9,578 件は公理一覧が全て一致した。
[Lean CI](../../../.github/workflows/lean.yml) の `--run` 13 本も成功した。

## 宣言の照合で見つかった差

`Reach.lean` の非システム宣言は 293,490 件から 101,854 件になった。残存モジュールに
属していた宣言は全て同名で残った。モジュールと宣言名の組まで比べると、Lean が生成する
[21 件の補題](ownership.csv) で記録されるモジュールが変わった。
そのうち `GeneralNominalRecursiveCandidates.generated.congr_simp` は退避した
`GeneralDictionaryOrdinaryTransport` から現行の `GeneralDictionaryRecursiveSemanticOrder`
に変わった。ほかの 20 件は残したモジュール間での差である。
両版で `Yulang` と `Yulang.EOFRoleInference` を import し、
`pp.fullNames`、`pp.universes`、`pp.explicit` を有効にした。
21 件の `#check` と `#print axioms` の出力はバイト単位で一致した。

`RecursiveExecution.sound` の型と証明本体から届く非システム宣言は
23 モジュール 1,635 件で、全件の名前とモジュールが一致した。
同定理の公理は `propext`、`Classical.choice`、`Quot.sound`。
この退避で統合設計 §6 の未対応項目の数は変化しない。

## Rust との照合

コンパイラと入力は[直前の計測](README.md)から変更していない。
そのリリース版 CLI と退避後にビルドした Lean で、[格納した関数 39 件](../2026-12-15-check-types-census/cycle/agreement.csv)、
[レコード更新 58 件](../2026-12-15-check-types-census/cycle/writes.csv)、
[再帰 42 件](../2026-12-15-check-types-census/cycle/recursive.csv)、
[parse の型引数 82 件](../2026-12-15-check-types-census/parse/slots.csv) を検査した。
4 つの CSV は全て保存値とバイト単位で一致した。
SCC は[保存済みのグラフ](../2026-12-15-check-types-census/projection/graphs.jsonl) 122 件を
`SccProjection.lean` で再検査し、[負例 4 件](../../../tools/census/scc_projection.py) は全て拒否された。
SCC の再抽出、固定 610 件と Y2 原文の実行時間の再計測は行っていない。

### Fresh の検査で見つかった owner のずれ

Fresh の分離ビルドは 1,014 ジョブ、許可公理の監査は 57,089 宣言で成功した。
`check.sh --jit` は途中の `run_dynamic --check` で停止した。
退避前の版でも最初の呼び出しが `Return(Num(0))` を期待して `Invalid` になった。
モデルは `opt` と `result` の次のローカル宣言を番号 2 としていた。
実際の prelude には `bound` と `range` もあり、`choice` の番号は 4 になっていた。
`run_program --check-consumers` の `both` も同じ原因だった。

`f18f04ae2` で比較器と JSON 出力にだけ対応付けを入れた。
`RunDynamic` ではモデル側の宣言番号と、ソース側で `choice::left` から得た番号を交換する。
誤った番号が交換後に正しい番号に化けないよう、両方向に置換する。
`RunConsumers` ではこの入力集合で一意な宣言名を使い、入力の宣言と返り値の宣言の同一性も照合する。
一般のスコープで同名の宣言を同一視する規則は導入していない。

修正後は `lake build Fresh --wfail` で確認した成果物を使って停止箇所から各コマンドを実行した。
スクリプト全体を先頭から再実行してはいない。`RunDynamic` 168 件と `RunConsumers` 34 件は、
追加したメタデータを除くと入力と期待値が修正前と一致した。
VM と JIT の動的 enum 呼び出しは値 536 件、停止 688 件、不正な呼び出し 612 件で一致し、
consumer は 60,804 回の実行で一致した。前に別の enum を追加して番号をずらした場合も同じ結果を得た。
`RunInstances`、`RunScalar`、`RunUnion`、`RunLists` も成功した。
`cargo fmt --all --check`、`cargo xtask check-graph`、`cargo check --workspace --locked`、
`run_dynamic` の単体テストと両 example の Clippy（`--features syntax,jit --no-deps -- -D warnings`）
も成功した。
