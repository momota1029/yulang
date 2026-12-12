# 固定ゴール v3（単相化）

**凍結 · 2026-12-12**

対象は v2 の純粋な非再帰の核。単相化の要件はオーナーの 2026-12-08 と 2026-12-12 の決定による。

[Spec.lean](Goal/Spec.lean) の冒頭 28,576 バイトは `origin/integration/m1-final` の
`00de348de4cb70baf7b381b6ce616f703a2a0277:goal-v2/Goal/Spec.lean` と同一である。
この v2 ファイルの SHA-256 は `1e57070ff8f34367a3179d73423c8e0595f3e64e638864c6c40655d69359520c`。
末尾で名前空間を開き直した。元の `Sound`、`Complete`、`Principal` の定義も量化範囲も変えていない。

## 四つ目の義務

外から項変数を与えず、解決済みの enum 宣言表だけを残す。任意の宣言表と式について、
`env = ⟨[], enums⟩` で `infer env e = .ok s` なら、計算可能な関数の出力
`out = monomorphize env e` が次の三条件を同時に満たすことを求める。

1. `Copy [] e out` が成り立つ。元の式のどの束縛をどこに複製したかをたどれる。
2. `Precision infer enums e out` が成り立つ。各値のコピーの型が、その参照ごとに精度の規則を満たす。
3. ある `t : MonoTy` で `MonoTyping enums out t` が成り立つ。出力全体を単相の規則だけで型付けできる。

成功した入力に別の前提は置かない。自由な項変数を含む式は空の局所環境で型が付かず、`Sound` により成功しない。
最上位の値は捨てるので `s.Instance t` は要求しない。制約を満たした上でなお自由な型変数は、たとえば `()` で埋めてよい。
具体型の条件は型変数がないこと。正の位置の `int | bool` も具体型である。
推論が失敗したときの単相化の出力は規定しない。

## 何を複製できるか

たとえば `let id = λx.x in {a: id 1, b: id true}` の右辺を二つに分けると、次の形になる。表記は核の説明用である。

```text
let [id₀ : int → int = λx.x, id₁ : bool → bool = λx.x]
in  {a: id₀ 1, b: id₁ true}
```

`Copy ρ e out` の `ρ` は、出力の de Bruijn 添字から元の添字を引く表である。
例の本体では `ρ = [0, 0]` となる。どちらの参照も元の `id` を指す。
右辺はすべて束縛を追加する前の表で照合する。兄弟のコピーや自分自身は参照できない。
本体では外側の各添字を元の式で一つ、出力でコピー数だけずらす。
lambda と case の腕では両側に同数の位置を足す。payload のワイルドカードも一つと数える。

- 複製できるのは `Expr.isValue` を満たす右辺だけである。計算の右辺は必ず一つ残して共有する。
  未使用の値にも一つ型を付けて残す。これは [§4.7 の値制限](../spec/04-types.md#L251-L260) と
  [§10.5.1 の二つの経路](../spec/10-inference-core.md#L158-L164) に合わせた。
- `CopyBlock` は複数に分けたとき、すべてのコピーに本体からの参照を求める。
  `Uses` は入れ子の束縛を数えて参照を探す。同じ型の参照は一つのコピーを共有する。
  使用型は変数を読むときの束縛の型とし、その後の型の拡大や要求の検査は数えない。
  [§4.7b](../spec/04-types.md#L286-L307) に従い、両方向に `Subtype` が成り立つ型を同じとみなす。
- それ以外の構文は一対一で対応させる。literal の中身、適用の左右、constructor の family と tag、
  [隠れる field も含めた順序とラベル](../spec/04-types.md#L83-L109)、腕の順序と pattern を保つ。

これで、型の付く定数へのすり替え、参照の取り違え、計算の複製や削除を排除できる。
コピーの並び順は一意に決めない。

## Lean 上の選択（監督者向け）

- 出力には専用の `MonoExpr` を使う。v2 の `Expr.letE` は一般化の有無も使用型も記録しない。
  そこで、一つの let に由来する単相 let を非再帰の一群として並べ、各右辺に `MonoTy` を書く。
  これで型付けとコピーの照合が同じ型を参照できる。添字 0 が先頭である。
- `MonoLocal` の環境に入るのは固定した供給型と lambda の入力要求だけである。
  変数参照時の右辺の再検査、一般化、スキームの具体化はない。`Subtype`、`Accepts`、引数の `Guarantees`、
  record と case の規則は v2 に合わせた。`MonoTy` と `Demand` はともに `Ty Empty` なので、
  関数、field、型適用の内側や不変区間の両端にも型変数を書けない。
- 宣言表の仮引数は入力側に残る。出力の constructor と pattern は `GroundTag.actual` に各実引数の
  正負の具体型を持つ。`GroundTag.Lookup` はこの指定済みの一組を宣言に照合する。
  `Coherent`、`Valid`、分解時の `Exposes` を通し、広げた区間でも保持した中心を両極で使う。
  [§6.5 の中心](../spec/06-roles.md#L389-L391)を分解時に選び直すことはできない。

## 凍結ファイルと証明の条件

[Main.lean](Goal/Main.lean) は計算可能な `Impl.infer` と `Impl.monomorphize` を用いて四つの義務を一つの定理にまとめる。

```lean
theorem main : Sound Impl.infer ∧ Complete Impl.infer ∧ Principal Impl.infer ∧
    Mono Impl.infer Impl.monomorphize := by sorry
```

凍結ファイルは [Spec.lean](Goal/Spec.lean)、[Main.lean](Goal/Main.lean)、[Smoke.lean](Goal/Smoke.lean)、[lakefile.toml](lakefile.toml)、[lean-toolchain](lean-toolchain) の五つ。[Impl.lean](Goal/Impl.lean) とそれ以外のモジュールは自由に変更・追加できる。

完了時の `main` の公理依存は `propext`、`Classical.choice`、`Quot.sound` の範囲に限る。`Impl.infer` と `Impl.monomorphize` はともに計算可能とし、`Classical.choice` と `sorryAx` への依存を認めない。`native_decide`、`axiom`、`implemented_by`、`extern`、`unsafe` は使用禁止とする。

リポジトリのルートから `sha256sum` で次の五つを照合する。

```text
ec659349dac0e5fad5ec4a5f59b25db15079bc4c62eafc71426ff5293db381c7  goal-v3/Goal/Spec.lean
0e8004b8df1bba17da9d068c4dc8edfdf7f6e9aae40303cfb927e69f5778c69b  goal-v3/Goal/Main.lean
a76ad34e1fd0c316337d6b1f754624ac5a96e6dd14c08e3dbe6a6b2460b87bad  goal-v3/Goal/Smoke.lean
3d3cf34c517e2173558a506fcae5174c1867d2662593bc6ad3d032ae08646203  goal-v3/lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal-v3/lean-toolchain
```

## 範囲と未証明の部分

[§10.2](../spec/10-inference-core.md#L23-L40) と v2 の保留方針を維持する。
たとえば不変な `list int` と `list bool` を別々の腕で作って `any` として捨てる場合、
宣言時や分岐時に共通の中心を強制しない。単一の `list 'x` を要求されたときに同じ中心で両方を満たす必要がある。

effect、handler、role、cast 宣言・挿入・実行、弱変数のファイル末尾での確定、union の実行時表現、
再帰 let・多相再帰・再帰型を含まない。v2 の比較に現れる cast 表の量化はそのまま残る。
宣言の検証や向きの計算も入力を作る側に置く。

一般の成功入力から有限なコピー群を計算する方法とその正しさ、四条件を同時に満たす実装の存在は未証明である。
特に v2 の値の参照には、要求側で直接右辺を再検査する導出もある。
たとえば `λf. λx. let y = x in f y` で `y` を引数に使うとき、
その要求に合う供給型をコピーに付けられることは別に示す必要がある。

## 決定

1. **各コピーには使用箇所が決める最も精密な型を付ける（オーナー、2026-12-12）。**
   多相束縛の参照ごとに、具体化する各型変数について、流入する値から来る下界があればその合併を取る。
   下界がなく要求から来る上界だけがあればその交差を取る。両方なければ任意の具体型でよい。
   制約のある変数に `any` を選べるのはプログラム自体がそれを必要とするときに限る。
   `id 1` は `int → int`、`id true` は `bool → bool` となる。
   一回の `id (if c then 1 else true)` なら、規則が指定する型は
   `(int | bool) → (int | bool)` である。v2 で表せる範囲は下記の通り。
2. **評価の保存は Mono に含めない（オーナー、2026-12-12）。**
   義務は構文と束縛の対応、単相の具体型による型付け、使用箇所ごとの精度の三つである。
3. **対象と自由な変数の扱い（オーナー、2026-12-08）。**
   外部の項束縛がない成功入力を対象とし、使用型ごとにコピーを作る。最上位の結果は捨てる。
   制約のない型変数は自由に埋められる。たとえば未使用の `id` は `() → ()` で一つ残せる。

## 使用箇所ごとの精度

`id` のスキームを `∀α. α → α` とする。矢印全体を `Subtype` で最小化すると、
入力では順序が反転する。そこで `Precision` は、入力と出力に共通する `α` の具体化を比較する。
推論の導出を保存する必要はない。

- `Slots` は値のコピーごとにスキームと代入を一組固定する。`Scheme.Allows` は v2 の
  `Scheme.Instance` の代入を明示し、正負の整合性、すべての制約、本体の妥当性を検査する。
  代入後の本体が、型を広げる前のスロットの型に一致しなければならない。
- `RhsScheme` は外側の束縛が空なら、元の右辺 `rhs` に対する
  `infer ⟨[], enums⟩ rhs = .ok s` の `s` を使う。外側に束縛があると、v2 の
  `Env.locals` の署名では任意の具体型や lambda の入力要求を渡せない。
  この場合は、出力の同じ位置でそのコピーの右辺に付けられる型に対して、健全かつ主となる
  局所スキームを証人に取る。各インスタンスが型付けでき、付けられる各型の下にインスタンスがあることを求める。
  `probe` は元のブロックと右辺を同じ環境で調べるための補助構文で、`Copy` が許す出力には現れない。
- `PreciseAt` は参照を一つずつ選ぶ。`K` はその位置に式を戻して出力全体を復元する関数である。
  選んだ参照だけを新しい外部スロットに向け、そこに同じスキームの別の具体化を置いて
  出力全体に型が付くかを調べる。ほかの参照、コピーの型、constructor の指定は固定し、
  捨てる最上位の型は固定しない。ブロックの外から来る要求もこの検査に効く。
- `Extreme` はこの条件を満たす代入全体を各変数に射影する。供給側を `never` にできなければ
  最小の組を求める。`never` にでき、かつ要求側を `any` にできなければ最大の組を求める。
  両端がそれぞれ可能なら追加の制限はない。`Below` の順序は供給側が `Subtype`、
  要求側がすべての cast 表での `Guarantees` である。各変数の極値を同じ代入で同時に満たす必要がある。

一つのコピーを共有するには、同じ代入が各参照でこの検査に通る必要がある。
冒頭の例で一つ目の参照だけを `int → int` に替えても、二つ目の参照はそのまま型が付く。
したがって一つ目で `any → any` は最小にならない。二回の呼び出しの引数をまとめて合併することもない。

### v2 で表せる合併

`case` の二つの腕が `1` と `true` を返す式には、最小の共通供給型 `int | bool` が付く。
一方、v2 の `Ty.union` は供給側にしかなく、矢印の入力は要求側である。
さらに [Smoke.lean](Goal/Smoke.lean) の `noUnionDomain` は、この合併を受け入れ、かつ
`Coherent` に従って同じ合併を返せる入力要求が存在しないことを示す。
両方の頭から `()` への cast がある表を考えると、合併には `()` の観測があるが、
空の表で両方の頭を受け入れる要求からはその観測を得られない。

オーナーは、入力側に union を書けない点を問題とせず、精度を v2 で表せる型の範囲で求めると決めた（2026-12-12）。
極値はこの範囲に限られる。上の一回の呼び出しについては
引数の合併までを検査した。指定された矢印を持つコピーの構成や、この場合にも `any` への拡大を
排除できることは示していない。v2 の型構文と整合性条件は変更していない。

## 検査

リポジトリのルートから Lean 4.35.0 で検査する。

```sh
cd goal-v3 && lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke
lake env leanchecker Goal.Main
```

[Smoke.lean](Goal/Smoke.lean) は手書きの式に対する証明である。
`sourceTyped`、`faithful`、`targetTyped` は元の型付け、二コピーとの対応、出力の型付けを順に示す。
`noConstant` と `noCapture` は定数への置換と誤った捕捉を排除する。
`twoPrecise`、`unusedPrecise`、`sharedAny` は右辺の推論結果を `∀α. α → α` と仮定する。
二コピーと未使用の単位型の例は精度を満たす。一つの `any → any` は `sharedGround` で対応と型付けを満たすが、
`sharedAny` で精度に反する。`sharedNotMono` は入力の推論成功とその出力を仮定して `Mono` を否定する。
`upperOnly` と `freeChoice` は上界だけの場合と両端が自由な場合の規則を確認する。
`branchJoin`、`unionArgument`、`noUnionDomain` は合併の最小性、分岐の型付け、入力要求の限界を示す。
`cellCopy`、`cellTyped`、`cellPrecise` は中心を `int` とした値の構築と分解を扱う。
`unusedTyped` は未使用の恒等関数の型付け、`computedShared` は計算の右辺が一つだけ残ることを示す。
`main` だけが `sorry` を含む。推論器と単相化器の実行は検査に含まない。
