# wrap が保持するエラー宣言の同一性

仕様 §5.7・§8 の `error_family::wrap` は成功側でも `result 'a error_family` を返す。§2.4 の use・再公開は同じ宣言を指し、新しい型を作らない。従って型注釈に書いた名前も成功側が保持する宣言の同一性と比較する。呼び出し側の名前や短縮名の文字列で比較してはならない。

統合前候補 418a3bd86: `my r:result int o::bad=o::bad::wrap: 7` は不整合と診断された（同じモジュールに `our error bad: gone` を定義する）。宣言の修飾名、use での別名、use と修飾名の混合、単純 use、標準 result の修飾、再公開、fail の枝、関数の入出力、同じ短い名前の別 module の型の正しい側で、それぞれ check/run が拒否された。トップレベルの短い名前、アンダースコア、通常 result::ok の対照と、異なるエラー宣言・値型不整合の負例は変えない。

§6との対応範囲: [Fresh.Effect.Errors.compile](../../../lean/Fresh/ScriptError.lean)では双方の分岐が固定する E に対して wrap と通常の実行が一致し、結果型の比較も同じ E で行われる。[Fresh.ModuleScope.nearest](../../../lean/Fresh/ModuleScope.lean) と [Yulang.GeneralNominalIdentities.source_identity](../../../lean/Yulang/GeneralNominalIdentities.lean) は宣言を判定する別の形式化である。既存 Rust は handler から canonical key を成功側の tag に格納している。この修正では同じ字句位置における型名解決を注釈に対して使い、従来の payload・行・分岐検査は保つ。Rust 全体から Lean への対応や一般の型引数を持つエラー族の新たな対応を示したものではない。型別名の展開も対象外。

独立の再現手順: `yuami check --types-full crates/yu-core/tests/fixtures/wrapped-error-family.yu` と `yuami run crates/yu-core/tests/fixtures/wrapped-error-family.yu`。期待出力は ok 7, ok 8, ok 9, ok 10, ok 11, 19, ok 12（各行）。実験 CPS の module/use の実行は未対応。元の版でも module 宣言は、型注釈を `result int _` に置き換えた対照で `Unsupported(ModDeclaration)` となる。そこで CPS については同一ファイルのトップレベルのエラー宣言（標準 result の修飾、`_`、成功・失敗、別の宣言、値型、型引数個数、未知名）を独立した CLI テストで検査する。Playground は同じ入力と型名編集の失敗・再実行を検査する。release CLI で上の公開型と七行の出力を得た。修飾名・別名・再公開・同名異型の追加対照でも check/run が期待どおりであった。CPS のトップレベル対照と Wasm の module/use 対照は別に検査する。

## wrap の結果に対する非修飾パターン

`case` で `ok` や `err` を非修飾で書いた場合、通常の enum と同じく、パターンを書いた位置で開かれている構成子を選ぶ（§2.4、§3b.2、§4.5）。`wrap` の実行時の専用タグは標準の `result` を表すため、別の enum から開いた同名の構成子を一致とみなしてはならない。名前が開かれた構成子でなければ、引数を持たない名前のパターンは結果全体を束縛する。

`lean/Yulang/CasePatterns.lean` の解決済み nominal パターンは型と構成子の識別子をともに比較する。統合設計の名前解決の規則も式・型注釈・パターンの宣言位置を共通の根拠とする。Rust では通常の enum と同じスコープ上の構成子解決と、既存のパターン行列の全体束縛経路を `wrap` の結果にも用いる。これによって新しい核のマッチング規則を加える必要はない。任意のソースからこの解決済みパターンへの対応を証明したものではなく、修飾名については別の照合が残る。

`crates/yu-core/tests/fixtures/wrapped-result-patterns.yu` で成功・失敗、ガード、全体束縛を確認する。同名の構成子を持つ `other` を `use other::*` で開けば、最初の `ok` の参照を曖昧と診断する。CLI の check/run および Playground の通常実行とソース編集で同じ契約を検査する。
