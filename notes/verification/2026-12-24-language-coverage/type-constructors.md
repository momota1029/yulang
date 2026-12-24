# 戻り値で決める role と型構築子の検証

2026-12-24。対象は [§4.2](../../../spec/04-types.md) と
[§6.1](../../../spec/06-roles.md) および [設計の確認範囲](../../design/2026-12-24-type-constructors.md)。
`c1b6727edc` に同時期の注釈検査を取り込んだ `65891a0bb2` で検証した。

```yulang
role Zero 'a:
    our zero: () -> 'a
impl Zero int:
    our zero () = 0
impl Zero str:
    our zero () = "s"
my fetch = Zero::zero
my i:int = fetch ()
my s:str = fetch ()
say i
say s
```

順に `0` と `s` を出力する。`Zero::zero` は関数なので型ごとに使える。
`Zero::zero ()` の結果を一度だけ束縛した場合、同じ結果を後から二つの異なる型にできない。
引数が不要な関数の入力は `()` であり、値だけを宣言する `our zero: 'a` は拒否する。
実装の選択が確定しない場合、最初に見つかった候補を使わない。

```yulang
type via 'f 'a = 'f 'a
struct pair 'a 'b {left:'a,right:'b}
struct wrap 'f 'a {value:'f 'a}
my keep (x:via 'f 'a): 'f 'a = x
my x:wrap (pair str) int = wrap {value:pair {left:"tag",right:42}}
say: keep [1]
say x.value.right
```

`pair str` の先頭引数と `int` の順を保つ。型別名には全引数を渡す。
実装が扱う別名の右辺は値の型、組、リスト、列挙型や構造体の適用など。
引数を取るレコード別名、関数を返す型別名、別名の部分適用は扱わない。
型ラムダの探索、種の多相性、任意の制約付き実装や関連型を含む全ての role への拡張は検証対象外。

## 照合

- [型構築子](../../../crates/yu-core/tests/script_rows/type_constructors.rs) は引数の入れ替え、
  別名、部分適用の先頭、フィールド、未使用の関数、無限の種、型と行の混同を検査する。
  モジュール内の非公開別名と同名の型の区別は `script_modules` が検査する。
- [メンバー](../../../crates/yu-core/tests/script_rows/result_members.rs) は効果の伝播、
  同じ継続の複数回の再開、弱い結果と多相な関数の区別、未使用の実装を含む不一致を検査する。
  `script_incremental` は編集で使う実装や種を切り替え、全検査と照合する。
- 既定スタックの `syntax` 構成で関連するテスト 815 件が成功、1 件は既定の除外。
  `cargo fmt --check`、`cargo xtask check-graph`、`cargo check --workspace`、
  `yu-core` の機能指定なし、Playground の Wasm 向け検査と LS・Playground の 22 件が成功。
- [TypeConstructors](../../../lean/Yulang/TypeConstructors.lean) は `lake build --wfail` と
  `lake env lean --trust=0 Audit.lean`、CI の実行例 24 件を照合した。
  新しい 6 補題で表示された公理は `propext` と `Quot.sound` の範囲。
  解決済みの型構築子、適用、代入、辞書キーが対象で、Rust の推論器全体との対応は未証明。

- `yu-core` の `syntax,pdf,jit,cps-experiment` 構成では 4,269 件が成功し、36 件を既定で除外した。
  フォントを指定して対象の 22 件を別に実行し、全件が成功した。
