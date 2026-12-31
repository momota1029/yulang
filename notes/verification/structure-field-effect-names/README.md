# 構造体の関数 field に書かれた effect の名前と引数数

構造体を使わなくても、field の型は宣言位置で名前を解決する（仕様 §4.6, §5.5）。
例えば次の宣言は、後の式を実行する前に `Unknown("missing")` となる。

```yuami
struct box 'a { value: () -> [missing] 'a }
say 1
```

型検査は書かれた field 型のすべての矢印の戻り行について、名前付き family を宣言位置の
effect 表から探す。入れ子になった矢印にも同じ検査を行う。

```yuami
act ask:
    our get: () -> int
struct box 'e 'a { value: () -> ['e, 'f, ask] 'a }
say 1
```

上では `'e` は構造体の引数、`'f` は field 内の局所量化変数、`ask` は
宣言済みの family である。いずれの変数も family 名として探さない。
glob、修飾名、宣言順、型引数付き family も通常の解釈に従う。
通常の family は宣言された引数数と一致しなければならない（仕様 §5.1）。
未使用 field でも、一引数の family を `[ask]`、零引数の family を
`[ask int]` と書けば、既存の field 行と同じ `Unsupported(TypeExpression)` となる。
組込みの具体化済み family は既存の許可行と同様に引数リストの省略を認める。
個々の引数の種と具体化はその検査に委ね、局所行や型変数はここで具体化しない。
名前の解決と具体化は別である。例えば次の `missing` は型名であって
effect 名でも推論変数でもない。構造体を使わなくても、宣言で拒否する。
`missing` を `int` に置き換えれば受理する。

```yuami
act ask 'a:
    our get: () -> 'a
struct box { value: () -> [ask (list missing)] int }
say 1
```

引数の型名と修飾された型の公開範囲は、通常の field 型と同じ宣言位置で解決する。
同じ band にある修飾型の宣言を解決し、値の輸出や非公開の型を型引数として受理しない。
行リテラルの中の effect を型名に読み替えない。型引数どうしの等価性や
組込み family の具体化との一致までを、この名前検査で判定するわけではない。

## 確認手順

```sh
cargo test -p yu-core --features syntax,cps-experiment --test structure_field_effect_names
node notes/verification/structure-field-effect-names/check-playground.mjs .
```

後者は Playground の Wasm がビルドされた checkout を指定する。
固定した成功・拒否例から通常検査、型表示、CLI 実行、明示 CPS、直接 API、
Playground の結果を検査する。モジュール宣言が明示 CPS の範囲外となる
既存の制限だけは、その診断と空出力を検査する。
拒否例では日本語を含む前置きの後の UTF-8 バイト範囲も比較する。
Playground の編集で既知の family を未定義名に変えた場合、後続式を実行せず、
元に戻せば最初の結果を得られることを検査する。

§6 の核には事前に解決したキーを渡すため、新しい型推論規則や Lean の定理は追加しない。
Rust のソースから核への一般の名前解決の対応は未証明である。
