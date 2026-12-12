# 固定ゴール v2（型構築子と不変区間）

**凍結 · 2026-12-12 · 区間比較と中心の決定を反映**

基準は `origin/integration/m1-final:goal/Goal/Spec.lean`（SHA-256 `f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67`）。
[Spec.lean](Goal/Spec.lean) はこの定義を複製し、有限の型適用を加えた。角括弧 `[L, U]` は説明用の閉区間で、ソースの構文には加えない。

## 何を推論の対象にするか

- 入力は名前解決済みの `Env` と `Expr`。出力は従来どおり `Except InferError Scheme`。式、値制限、値の let の再検査、計算の let の単相共有、record の先勝ちを維持した。[§4.3](../spec/04-types.md#L83-L109)、[§4.7](../spec/04-types.md#L251-L260)、[§10.1–2](../spec/10-inference-core.md#L9-L40)、[§10.5.1](../spec/10-inference-core.md#L146-L162)
- `EnumDecl.modes` は宣言時に決まった引数の向きの列。各 tag の payload 注釈はその長さを上限とする `Fin` で仮引数を参照する。有限の `box 'a` は共変、`'a -> ()` だけを格納する型なら反変、正負に使う引数は不変。未使用の引数も位置を残す。宣言の解析と向きの計算は入力の作成側に置いた。[§6.5 L442–449](../spec/06-roles.md#L442-L449)
- `Ty.tycon` の頭は解決済みの family 番号と向きの列で識別する。異なる名前、引数個数、向きの列を取り違えないよう `Probe.applied` で区別する。引数なしの `Ty.nominal` は空の列の略で、従来の `Head.nominal` と cast 表を使う。旧宣言は `modes := []` とし、閉じた注釈の変数型を `Empty` から `Fin 0` に移す。[§4.4](../spec/04-types.md#L121-L139)、[§4.6](../spec/04-types.md#L212-L232)、[§10.2](../spec/10-inference-core.md#L23-L25)
- `EnumDecl.signature` は payload を記述順にカリー化し、結果を同じ仮引数列への型適用にする。`ctor` の一回の使用につき署名全体を一度具体化する。部分適用は既存の `app` で表せる。`caseE` の各 constructor pattern は同じ対象型から宣言と tag を引き、個数を照合し、一つの代入で全 payload を束縛する。網羅性は従来の平坦な全 tag または default。単一 constructor の struct も、必須の位置引数だけならこの形で試せる。[§4.5](../spec/04-types.md#L182-L201)、[§3b.4](../spec/03b-patterns.md#L98-L109)、[§10.35](../spec/10-inference-core.md#L1529-L1547)、[§10.36](../spec/10-inference-core.md#L1694-L1700)

## 観測と区間

`TyArgs` は外側の極性 `p` に応じて次の情報を持つ。`AnnotationTy.applied` は解決済みの一つの注釈を各位置に埋め込む。union は正、intersection は負のままで、注釈にどちらも追加しない。[§4.2](../spec/04-types.md#L39-L48)、[§4.7b–8](../spec/04-types.md#L286-L313)

| 向き | 引数の型 | 同じ family の同じ位置を調べる `Probe.slot` |
| --- | --- | --- |
| 共変 | `Ty α p` | `output` で中身の観測をそのまま要求する。 |
| 反変 | `Ty α p.flip` | `input` で渡せる引数を試す。関数の入力と同じく比較の深さを一つ下げる。 |
| 不変 | `lo : Ty α .producer` と `hi : Ty α .demand` | `upper` は要求の上端から供給の下端へ観測を移す。`lower` は要求の下端から供給の上端へ観測の不成立を移す。 |
| 未使用 | 位置のみ | 引数への要求を作らない。 |

`G_C(A,B)` を「表 C の下で B の全観測が A でも成立する」と書く。これは `Guarantees` の意味で、両辺を同じ表で読む。
`Accepts C S D` は両辺の `Valid` を検査し、空表での D の観測を C での S に要求する。`Subtype S T` が要求するのは両辺の妥当性と、**全表 C・全要求 D** での `Accepts C T D → Accepts C S D`。式の検査と `Bound.accepts` は空表を使う。この区別は旧目標のまま。妥当性を独立に課すのは、空区間を含む型が `any` や空の要求集合を通じて紛れ込むのを防ぐためである。

### 区間の比較

`TyArgs.Valid` は各区間の両端を再帰的に検査し、すべての表 C で `G_C(lo, hi)` を要求する。以下、全表での G を `<:` と書く。妥当な供給区間 `[a,b]` と要求区間 `[c,d]` を `Accepts` で比較すると、不変位置から生じる制約は次の二つだけである。

- `upper` は d の観測が a にもあることを求める。これが `a <: d` である。
- `lower` は c にない観測が b にもないことを求める。対偶を取ると `c <: b` になる。

各テストは外側の cast 表から独立した一つの表で両端を読む。端点の中に不変位置があれば、そこで同じ比較を繰り返す。たとえば `Cell [int,any]` と `Cell [int,int]` はどちら向きにも重なる。[§6.5 L436–441](../spec/06-roles.md#L436-L441)

### 同じ実引数の共有

`TyArgs.mergeInv` は同じ実引数に課す二区間を `[L₁ | L₂, U₁ & U₂]` にまとめる。union の観測には両枝が必要で、intersection の観測には片方で足りる。したがって `Valid` は元の `L₁ <: U₁`、`L₂ <: U₂` と、交差する `L₁ <: U₂`、`L₂ <: U₁` を通常の端点比較で検査する。[§6.5 L436–439](../spec/06-roles.md#L436-L439)

`Bound.within i L U` の i は実引数の名前（中心）である。`Scheme.Instance` はすべての制約と本体に同じ代入を使う。`Coherent` と `Assignment.Within` を合わせると `L <: i⁻ ≃ i⁺ <: U` となり、同じ i への制約を一つの代入で満たす必要がある。`[int,int]`、`[never,any]`、`[bool,bool]` は隣同士が重なるが、三つを満たす一つの中心はない。別々に構築した値はそれぞれの中心を持つ。[§6.5 L389–391](../spec/06-roles.md#L389-L391)

`TyArgs.centered i L U` は中心を含めた区間を `[L | i⁺, U & i⁻]` として保持する。式を広げる `Subtype` は、その後の要求も元の式で満たせることを検査する。区間の重なりだけを連鎖させて中心を取り替えることはできない。`Pattern.binds` は `Ty.Exposes` で宣言の結果型と照合し、点ならその両極、広げた区間なら中に残した中心の両極を使って全 payload を具体化する。たとえば `mk x f` では x の型が i⁺、f の引数型が i⁻ となる。閉じた型に対する判断なので、未知の中心は代入を量化して表す。

旧 Lean で参照したのは [宣言ごとの向き](../lean/Yulang/CommonDeclaredNominalVariance.lean#L20-L68)、[区間の合流](../lean/Yulang/CommonInvariantIntervals.lean#L21-L82)、[入れ子の四条件](../lean/Yulang/CommonRecursiveNominalIntervals.lean#L29-L46)、[共有と別々の出現の区別](../lean/Yulang/GeneralNominalIntervalLaws.lean#L4-L41)。
[11 月 8 日の設計](../notes/design/2026-11-08-b5-interval-invariance.md#L93-L137) と [当時の到達範囲](../notes/handoff/2026-11-08-m1-b5-interval-results.md#L8-L18) に対し、共有名は 11 月 14 日の仕様を優先した。[三つの区間の例](../notes/design/dots-cycle-553-shared-invariant-witness.md) も参照した。旧体系の定理をこの極性付きの定義へ移す証明は含まない。

## 決定

1. **不変区間は重なりで比較する。** 同じ実引数への制約は中心を共有して合流させる。出典はオーナーの規則（2026-12-12 再確認）と [§6.5](../spec/06-roles.md#L436-L439)。
2. **分岐の合流は要求まで保留する。** `list int` と `list bool` は結果の二つの下界になる。`any` で使うだけなら通る。`list 'x` を要求した時点で一つの `'x` に両方の制約がかかり、型エラーになる。出典はオーナーの決定（2026-12-12）と [§10.2](../spec/10-inference-core.md#L38)。
3. **不変位置の端点は全 cast 表で比較する。** 凍結済みの核に合わせた監督者の Lean 上の決定。
4. **分解した payload は広げた後も中心に束縛する。** 出典は [§6.5 の中心を明示する決定](../spec/06-roles.md#L391)（オーナー、2026-11-14）。
5. **宣言の検証は `Typing` の外に置く。** 監督者の Lean 上の決定。向きの算出は [§6.5](../spec/06-roles.md#L442-L449) に従う。`Env` は検証証明を持たず、三命題は任意の入力を量化する。
6. **引数付きの頭全体への直接 cast は扱わない。** 監督者の Lean 上の決定。`Head.nominal` で扱うのは引数のない頭に限る。

## 範囲と検査

再帰型、Mono の拡張、effect・handler・role、cast 宣言と実行、弱変数の EOF 確定、構築位置への変換の挿入、区間の表示・正規化を含まない。保留は制約を同じ名前に残すところまでで、解決手順は規定しない。[§6.5 L451–460](../spec/06-roles.md#L451-L460)
struct の名前付き field、既定値、rank 2、alias 展開、一般の pattern 行列も対象外。[§4.4](../spec/04-types.md#L133-L156)、[§4.6](../spec/04-types.md#L227-L249)

[`Sound`、`Complete`、`Principal`](Goal/Spec.lean) の文と量化は旧版と同じ。[Main.lean](Goal/Main.lean) は計算可能な `Impl.infer` を用いて三条件を一つの定理にまとめる。凍結時点では `main` に証明の穴が一つある。旧体系に対する保存・反映、推論の決定可能性、主型の存在も未証明である。

### 凍結ファイルと証明の条件

凍結ファイルは [Spec.lean](Goal/Spec.lean)、[Main.lean](Goal/Main.lean)、[Smoke.lean](Goal/Smoke.lean)、[lakefile.toml](lakefile.toml)、[lean-toolchain](lean-toolchain) の五つ。[Impl.lean](Goal/Impl.lean) とそれ以外のモジュールは自由に変更・追加できる。

完了時の `main` の公理依存は `propext`、`Classical.choice`、`Quot.sound` の範囲に限る。`Impl.infer` は計算可能とし、`Classical.choice` と `sorryAx` への依存を認めない。`native_decide`、`axiom`、`implemented_by`、`extern`、`unsafe` は使用禁止とする。

リポジトリのルートから `sha256sum` で次の五つを照合する。

```text
1e57070ff8f34367a3179d73423c8e0595f3e64e638864c6c40655d69359520c  goal-v2/Goal/Spec.lean
34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  goal-v2/Goal/Main.lean
f0fcf1c49bd379a50cd8ceac75816a88d17e55174a603528371e812539c4615f  goal-v2/Goal/Smoke.lean
db8ab28ed74b546022c4ff1b6aa098bc1398d6be87bd066f04fdd3b5b41c8b50  goal-v2/lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal-v2/lean-toolchain
```

### 検査

リポジトリのルートから Lean 4.35.0 で検査する。

```sh
cd goal-v2 && lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke
lake env leanchecker Goal.Main
```

[Smoke.lean](Goal/Smoke.lean) の `cell_overlap` は不変引数を一つ持つ同じ頭について、両区間の妥当性と二つの交差条件が受け渡しの必要十分条件であることを示す。`merge_checks` は合流の四条件を、`centered_valid` は整合的な代入の下で中心を含めた区間の妥当性と `Assignment.Within` が同値であることを示す。`shared_conflict` と `separate_ok` は同じ制約を一つの名前に課した場合と二つに分けた場合を比べる。`open_center` は中心が両端の間にある任意の整合的な代入で、広げてから分解した `f x` が型付けできることを示す。

末尾では不変引数を一つ持つ family 2 で `list` の頭を表す。`arms_any` は二腕を独立に `any` へ広げる例である。`reject_shared` は同じ二腕のどの共通結果型も、一つの整合的な代入による `list 'x` の要求を満たせないことを示す。これらは宣言的な判断の検査であり、推論器の実行結果ではない。
