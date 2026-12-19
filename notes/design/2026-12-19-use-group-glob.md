# グループ内の glob と明示名

Status: Authoritative

2026-12-19 のユーザー決定。[宣言の仕様 `2.4](../../spec/02-declarations.md)と
[構文](../../syntax-reference/ja/src/statements/binding-use.md)のうち、パスに続くグループを対象とする。

`use m::{x, *, y as z}` の各項は独立した `UseTree` を作る。中央の項は
`UseTree(UseGlob(Star))` であり、ヘッダーに残す経路は `m`、選択は glob となる。
前後の二項の経路は `m::x` と `m::y`、最後の項の別名は `z` である。
`*` に前後のコンマや改行を含めない。ほかの項と同じ区切り・欠落・再開規則を適用する。
単独の `use *`、除外グループ、[閉じ記号の扱い](2026-09-12-successor-use-group-foreign-close-topology.md)
は変更しない。

`*` の位置を移しても明示名が優先される。個別に選ばなかった名前の曖昧さは使用時に検査する。
再公開でも同じ宣言の初期化や型の一般化を繰り返さない。既存の `without` は引き続き
特定の名前を開かないときに使う。

[SiblingModules](../../lean/Yulang/SiblingModules.lean) の核では一つのグループを
`Import.named`、`Import.glob`、`Import.named` の列に展開できる。`lookup` は
`Header.named` に値があるときそれを返し、ないときだけ `glob_exact` の一意性条件を使う。
新しい計算規則は加えない。CST からこの列への変換と Rust の再公開処理全体の対応は未証明。
