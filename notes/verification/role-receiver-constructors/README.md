# role 実装の受け手に書いた引数なしの構成子名

[§3b.1–2](../../../spec/03b-patterns.md) の名前束縛と
[§6.1](../../../spec/06-roles.md) の受け手を、同じ字句的な名前解決で検査する。

```yuami
role Read 'r:
    our r.peek: int -> int
impl Read int:
    our nil.peek u = 42
say: (7).peek(3)
```

`nil` は prelude から見える引数なしの構成子であり、新しい受け手の
名前にできない。したがって実装本体がその名前を使わなくても、辞書を
呼ばなくても、宣言時に受け手の位置を拒否する。別の enum の引数なしの
構成子も `use color::*` で開いた場合には同様である。開いていない
構成子の名前や、引数付きの構成子の裸の名前は名前束縛のままである。
同じ名前を複数の wildcard import が提供すれば既存の曖昧診断となる。
値の束縛による構成子の名前解決の規則も変更しない。

単項 role、鍵のある role、直接の field 読出しに最適化される辞書で、
既存の追加引数の名前検査を受け手にも用いる。構成子を値として使うこと、
一般の pattern 対応、role 以外の method、個別 import の実装範囲は
この修正の対象ではない。

[MethodArguments](../../../lean/Yulang/MethodArguments.lean) の
受け手と引数の配置は変わらず、名前解決後の束縛を扱う。
統合推論設計の [§6](../../design/2026-12-15-unified-inference.md) に
検査範囲を記述する。Rust のソースから核への新しい対応定理は主張しない。

## 確認方法

```sh
cargo test -p yu-core --features syntax,cps-experiment --test role_receiver_constructors
node notes/verification/role-receiver-constructors/check-playground.mjs .
```

通常の API、CLI の検査・型表示・通常実行・直接 CPS と Playground で、
診断、後続文が実行されないこと、UTF-8 の受け手位置のバイト範囲を
確認する。成功例では開いていない構成子、引数付き構成子、通常の名前と
鍵付きの辞書の値を保持する。Playground の編集では正常な受け手の名前
を `nil` へ変えて拒否し、元に戻したときに以前の結果へ復帰することを
確認する。
