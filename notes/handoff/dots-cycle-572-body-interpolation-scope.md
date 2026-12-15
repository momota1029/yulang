# C572: C570 の文字列 RHS の境界

C570 seed 元ファイルの ShowPack member の `"pack"` だけを `"%{u}"` に置き換えた。どちらも 481 bytes、当該 StringLiteral は同じ 313..319。ほかの宣言・呼出し・span は全て同一。最初の四本の元 parser 試験を置き換えるものではない。

- `integration/m1-final@dafc59e8` の実 `parse_file` で両者は無回復・無診断。先者には `StringInterpolation` が0、後者には1。再文字列化はいずれも元 bytes と一致。補間の node 種別は位置を見ただけでは分からない。
- [C570 の固定 source grammar](https://github.com/momota1029/yulang/blob/972ef645ea52fdd301d5eccb3a9d0bcb7b497bcc/lean/Yulang/GeneralDeclarativeI65I74SurfaceA1Goal570.lean) の `SourceSpelling` は引用符・バックスラッシュ・LF・CR を内容から除くが、`%{...}` は除かない。元 AST の body を同じ span の `"%{u}"` の内容（記号列 `%{u}`）に替えた例について、`SyntaxScope`、実 `CallAt`、元 seed と同じ独立 `Selects` を strict Lean kernel で同時確認した。凍結 Prop の反例ではない。元の `BodyExact` は body の bytes/場所を扱い、実行意味を計算していない。
- 現行 [§3.1](https://github.com/momota1029/yulang/blob/dafc59e8f459012345123c374858ff30c7712323/spec/03-expressions.md) は補間が `Display` を使うと定めている。単なる平文リテラルの typed body としては扱わない。S1 で raw の元位置と body 種別を落とさず、S2 で平文と補間を区別する。補間を黙って whitelist 外にして固定 `SyntaxScope` の全称命題が閉じたことにしない。必要なら「平文」の局所定理を別名で立て、固定 A に何が残るかを区別する。

検証: 隔離 harness の `cargo run --locked --offline -p yu-syntax --example dots_scope_interpolation_572 -- 1.yu` と、比較する二つの独立 grammar / CST の検証を分離。Lean 4.35.0 `--trust=0 -DwarningAsError=true` と Rust はどちらも exit 0。型付け・実行、原仕様・凍結ファイル・parser の変更はしていない。
