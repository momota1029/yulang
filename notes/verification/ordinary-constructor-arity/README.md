# 値の型注釈における型構築子の引数個数

§4.2 に従い、通常の関数・ラムダ・値注釈、矢印の両端、積の要素、
名前つきフィールド、標準の列要素として書いた値型は、既知の型構築子に
必要な引数が欠けていたり余分だったりしてはならない。型を使う関数が
一度も呼ばれなくても、int int や list だけの値型は Arity となる。

既存の名前検査と名前の可視範囲を保つ。高階構築子の引数としての部分適用、
位置つき enum payload の区切りが曖昧な表面形、同じ綴りを持つ局所宣言、
先の必須フィールドに隠れる型と呼び出し形の型適用に、この先行検査が
新しい値種・個数の制約を課すことはしない。解決済みの型構築子を扱う
核の方針との対応を記録するが、任意の適用を elaboration できることや、
一般の §6 のソース対応は主張しない。

同条件の release CLI を用意し、リポジトリのルートから実行する。

    python3 notes/verification/ordinary-constructor-arity/check.py "$candidate" --before "$base"
    python3 notes/verification/ordinary-constructor-arity/check-local.py "$candidate" --before "$base"
    python3 notes/verification/ordinary-constructor-arity/check-shadow.py "$candidate" "$base"

通常の入口と連結モジュール、check と run の診断、公開型・値の不変性を
比較する。Playground の Wasm を本番と同条件で build した後、UTF-8 の位置、
編集後の拒否、fresh 実行と一致する診断、元の正常な文書への復帰を確認する。

    node notes/verification/ordinary-constructor-arity/check-playground.mjs "$PWD"
    node notes/verification/ordinary-constructor-arity/check-local-edit.mjs "$PWD"
