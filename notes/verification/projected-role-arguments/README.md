# 関連型から決まる二つのメソッド引数の括弧

関連型を使う role メソッドで `our f.combine l r = l + "|" + r` と書けば、二つの引数の値を順に読む。名前だけを括弧で囲っても引数の個数や順番は変わらない（仕様 [§3.4](../../../spec/03-expressions.md)、[§3b](../../../spec/03b-patterns.md)、[§6.1](../../../spec/06-roles.md)）。統合前候補 418a3bd86 および work/dots-main の 810d2f64 と同じソース木の版では左右どちらの名前も `((l))`・`((r))` のようにすると `Unsupported(Pattern)` となる。他方、括弧のない `true` や `nil` は既に CLI の事前検査で `RefutableParameter` と拒否されており、誤受理は確認されていない。

通常の一引数メソッドと同じ括弧除去・字句スコープでの名前束縛の検査を、関連型で型が定まる二つの引数にも使う。コンマを含むタプル、Unit、alias、型注釈を新たに許容する修正ではない。括弧付きのリテラルや可視の nullary 構成子は名前束縛として扱わない。括弧なしのリテラルについて既存の事前診断は変更しない。

§6との範囲: ScopedCasePatterns の bind と literal の区別、DictionaryParameters の methodType が表す引数列を、正しい名前の束縛について保持する。MethodArguments の linked_application が扱うのは一つの追加引数であり、二つの関連型引数について新しい一般定理や Rust と Lean の対応を主張するものではない。

再現例は `crates/yu-core/tests/fixtures/grouped-projected-role-arguments.yu`。通常呼び出しと部分適用の双方を検査し、順番が入れ替わっていないことを確認する。期待出力は `left|right` と `first|second` の二行。CLI（check、run、CPS）と Playground の確認対象に含める。debug CLI の独立比較では上の入力のほか、片側・両側の括弧、入れ子の括弧、未使用の本体、ワイルドカード、同名・受け手との衝突、Unit・タプル・alias・注釈、可視性の異なる構成子を含む 56 入力を三つのモードで検査した。各版で予期した合否・出力・診断の 168 件すべてに一致した。各モードで受理は 6 件から 22 件へ増え、残り 34 件の負例を拒否した。括弧のないリテラルの RefutableParameter は維持した。Playground の Wasm でもこの入力・同じ字句の編集・復元を検査し、期待どおりであった。
