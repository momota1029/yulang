# 型引数を持つ構造体の field の名前解決

[§2](../../../spec/02-declarations.md) の名前解決と
[§4.4, §4.6](../../../spec/04-types.md) の構造体の宣言を、
構造体を使う式の有無によらず検査する。

```yuami
struct box 'a { value: 'a, other: opt missing }
say 1
```

`'a` は構造体の型変数だが、`missing` は値の型を指す名前である。
存在しない名前なので、宣言を使わなくても診断を出し、後続の文を実行しない。

型引数を持つ構造体にも、すべての構造体の登録と種の検査の後で、
従来の署名の名前解決を field に適用する。field ごとの新しい種推論や
型引数の個数に関する新しい診断は導入しない。宣言の型引数、field 内で
量化される変数、既に解決した型別名、前方参照と再帰的な型を保つ。

統合推論設計の [§6](../../design/2026-12-15-unified-inference.md)
では、核に現れる型の名前空間は解決済みである。この変更は Rust の
名前解決の検査範囲を広げるものであり、核に規則を加えず、ソースとの
一般の対応の証明でもない。

## 確認方法

```sh
cargo test -p yu-core --features syntax,cps-experiment --test generic_structure_field_names
node notes/verification/generic-structure-field-names/check-playground.mjs .
```

検査には、裸の未定義名、名義型の引数の未定義名、矢印の端点、高階の
型引数と併存する未定義名の拒否を含める。対応する正常な宣言、別名、
前方参照、再帰、module で修飾した型名を保持する検査も含める。
API、CLI の通常の検査・型表示・実行、直接 CPS、Playground で
診断の有無、出力と UTF-8 のバイト範囲を確かめる。Playground では
field の名前を未定義名へ編集してから戻す場合も調べる。
module で修飾した型名の正常例は、普通の検査と実行および Playground で
成功することを要求する。module 宣言は明示的な実験 CPS の既存の対応範囲外
（`Unsupported(ModDeclaration)`）なので、この経路のみ同じ拒否診断と
空の標準出力を検査する。直接 CPS の実行成功例には数えない。
