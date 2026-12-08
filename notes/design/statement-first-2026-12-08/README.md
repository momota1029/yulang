# 型推論で証明する三つの約束

状態は**レビュー用の草案**（2026-12-08）。[Spec.lean](../../../lean/Yulang/Goal/Spec.lean) の型・型付け規則・三つの述語と、[Main.lean](../../../lean/Yulang/Goal/Main.lean) の定理文を固定する。[Impl.lean](../../../lean/Yulang/Goal/Impl.lean) は証明者が実装する。[Effects.lean](../../../lean/Yulang/Goal/Effects.lean) は将来の effect 付き推論の下書きで、今回の固定の対象外とする。

## (a) 三つの定理

### 1. 健全性

推論が成功したら、返った型のひな形には少なくとも一つ具体例があり、そのひな形から作れる型はどれも、同じ環境で型付けの規則から導ける。たとえば次の式には `int -> int` も `bool -> bool` も使える。

```yulang
\x -> x
```

### 2. 完全性

型付けの規則で型を一つでも付けられる式なら、推論は同じ環境で成功する。たとえば次の式では、`id` の型を使うたびに選び直せるので、二つの field が違う型でも成功する。

```yulang
my id = \x -> x
{ n: id 1, b: id true }
```

### 3. 部分型付けまで含めた主型性

規則で付けられる型はすべて、推論が実際に返したひな形から型を一つ作り、それを部分型付けで広げて得られる。たとえば下の関数には `{x: int} -> int` を作ってから、余分な field を持つ引数に限定した `{x: int, y: bool} -> int` も付けられる。

```yulang
\r -> r.x
```

完全性があるので、いつも失敗を返す実装は `1` で条件を破る。健全性と主型性を合わせると、どの式にも同じひな形を返す実装も通らない。たとえば `1` と `true` に共通して付けられる広い型 `any` だけでは、主型性が求める `int` と `bool` をそれぞれ取り戻せない。型を一つも表さないひな形での成功も健全性に反する。

## (b) 今回の範囲

- 名前解決を済ませた式を受け取る。変数、ラムダ、関数適用、非再帰の `my`、整数・真偽値・unit、必須 field の record と field access が入る。`my` は構文上の値のときに一般化できる。外から捕まえた単相の型は各使用箇所で共有する。
- 通常の `enum` は型引数なしに限る。constructor は値として取り出せて、引数が複数なら一つずつ渡せる。`case` は一つの enum の constructor を、引数位置の名前や `_` と合わせて照合できる。裸の名前や `_` で残りも受けられる。すべての腕を検査し、一つの結果型に広げる。腕の順序は構文に残す。
- 型には `never`、`any`、関数、union、intersection、record、名前付きの enum が入る。型の木は有限とする。型引数付きの enum・list、再帰型、再帰する `my`、record の spread・省略可能な field、入れ子の pattern・guard・literal pattern、polymorphic variant、注釈の処理、role、method、cast、effect・operation・handler は今回の対象外。
- 次の `case` は二つの constructor を覆い、結果は `int` になる。型を決める時点では、`answer::some 1` にも enum 全体の型 `answer` を使う。[仕様 §4.5](../../../spec/04-types.md#L160-L210)・[§3.7](../../../spec/03-expressions.md#L227-L268)・[§3b.4](../../../spec/03b-patterns.md#L98-L125)

```yulang
enum answer = none | some int
case answer::some 1:
    answer::none -> 0
    answer::some n -> n
```

## (c) 元にした定義と今回書いた定義

型付けは Simple-sub の宣言的規則を出発点とする。関数の引数を一つの型として扱い、適用で引数を関数の要求に合わせ、部分型付けで結果を広げる。推論の入口は Simple-sub の `typeTerm` と同様に環境と式だけを受け取り、上下の型の境界を扱って型のひな形か型エラーを返す。MLsub と Simple-sub の主型性はそれぞれの体系についての結果であり、この草案では yulang の規則も合わせて証明する必要がある。[Parreaux, ICFP 2020, §§3, 5.2–5.3](https://doi.org/10.1145/3409006)・[Dolan と Mycroft, POPL 2017, §§3–5](https://doi.org/10.1145/3009837.3009882)

- **そのまま使う定義。** 値型を [`CommonNominalFinite.Ty`](../../../lean/Yulang/CommonNominalFinite.lean) に移し、[`CommonNominalFullDemand.ProducerLe`](../../../lean/Yulang/CommonNominalFullDemand.lean#L176-L193) で比較する。入力・出力の effect 行は `Unit` に固定する。比較の意味と仕様との差は (e) に記す。
- **既存の規則を移した箇所。** [`Core.Expr`](../../../lean/Yulang/CoreExpr.lean) の、束縛位置を番号で参照する方法と腕の順序を引き継ぐ。元の構文には effect、cast、guard、default も入るので、今回の式・literal・pattern は別の小さな型にした。型付けの let は [`Inference.Typing`](../../../lean/Yulang/Inference.lean) に倣い、値の右辺はその定義時の環境で参照ごとに型付けし直す。計算する右辺は一つの型を全参照で共有する。未使用の右辺も型付けが要る。[`Core.Case.Typing`](../../../lean/Yulang/CoreCase.lean) からは型付けと網羅性をそれぞれ前提にする形を取り、今回の constructor の範囲に絞った。[仕様 §4.7](../../../spec/04-types.md#L251-L284)・[§10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§3.7](../../../spec/03-expressions.md#L227-L268)
- **新しく書いた定義。** 式と型の範囲、有限の環境と enum 宣言表、独立な `Typing`、型のひな形 `Scheme` と具体化を定義した。ひな形には型変数、型の上下関係を表す有限個の条件、結果の型を持たせる。これは Simple-sub が内部で追跡する境界を型のひな形として残す案で、条件付きの型という点では HM(X) に沿う。返却時点で型が一つ以上作れることを保証し、残す条件は具体化の意味に含める。型の条件が同じ型の集合を表せばよく、内部表現の一致は求めない。[Odersky・Sulzmann・Wehr, HM(X), 1999](https://graphsearch.epfl.ch/en/publication/5d9b1378-f5c5-43f5-9e76-b356c94e635a)・[仕様 §10.26.5](../../../spec/10-inference-core.md#L921-L979)
- `Impl.infer : Env → Expr → Except InferError Scheme` は、Lean が終了を検査する計算可能な関数とする。呼び出し側は候補・制約・探索上限を渡さない。入口が最後の求解まで受け持ち、成功は具体化を少なくとも一つ持つ scheme に限る。未解決の義務を持ち越す場合は内部で明示して再開する。今回の公開結果は、具体化に部分型付けを適用して得られる型の範囲を表す。[仕様 §10.26.5 決定 1・5](../../../spec/10-inference-core.md#L921-L979)

### yulang が足した二つの仕組み

- **不変区間。** `list 'a` のように無限に入れ子になりうる型引数は不変とする。仕様の区間は下限と上限の組で、実際の引数を共有するときは別に名前（中心）を持ち、`下限 ≤ 中心 ≤ 上限` を満たす。たとえば `list int` と `list bool` をまとめるとき、引数だけを `int | bool` に広げても共通の上位型にはならない。外側の union を使えるので、この例だけで型全体の順序から合流が消えるわけではない。Simple-sub の共変・反変に沿う合流と主型化をそのまま使えるかが問題になる。effect のない式でもこの型を扱えば必要になる。今回は型引数のない enum に絞るので、三定理は現案のままでよい。追加時は型の文法と `Instance` を拡張し、中心を共有する具体化について同じ三つの量化で成立するかを調べる。[仕様 §6.5](../../../spec/06-roles.md#L402-L411)・[§10.3.1](../../../spec/10-inference-core.md#L44-L54)
- **effect 行の引き算。** `catch` では、見えていて payload 全体を覆う operation の出現だけを対象の行から引き、残りに各腕の effect を足す。同じ名前でも保護された出現は残り、shallow な継続には元の計算の行が残る。引く対象が決まっていれば行の和と両立するが、未知の行、保護、型引数の相関を含めた求解でもすべての解を保てるかは、Simple-sub の完全性や主型性からは分からない。引き算は [Effects.lean](../../../lean/Yulang/Goal/Effects.lean) の handler の行に置いた。将来の健全性は、値の型と即時 effect 行の**組**を具体化し、その組を型付けで導ける形に変わる。純粋な核の定理に変更はない。[仕様 §5.2–5.5](../../../spec/05-effects.md#L39-L142)・[§10.3.1–10.3.3](../../../spec/10-inference-core.md#L42-L87)

## (d) 固定前の問いへの回答

### 決定済み（spec より）

- **Q1 範囲。** 初回は (b) の純粋核を採用する。型引数なしの通常の enum と、payload の位置に名前または `_` だけを置く平らな `case` から始める。型は有限木に限る。これは草案の範囲の既定値で、言語全体の enum や pattern を狭める決定ではない。[仕様 §4.5](../../../spec/04-types.md#L181-L210)・[§3b.4](../../../spec/03b-patterns.md#L98-L125)
- **Q2 網羅性。** 同じ nominal enum の全 constructor を列挙するか、残りを裸の名前か `_` で受ける。全 arm を型検査し、実行時は最初に合う arm を選ぶ。enum の constructor を直接書いてもその型は enum 全体なので、既知の式の tag 一つに網羅性を狭めない。複数の nominal enum を一つの constructor 照合で混ぜることは、この核の外に置く。[仕様 §3.7](../../../spec/03-expressions.md#L227-L266)・[§3b.4](../../../spec/03b-patterns.md#L98-L109)・[§4.5](../../../spec/04-types.md#L181-L201)
- **Q4 主型の表現。** 有限個の部分型制約を持つ scheme を返す。決定 2 に従い、制約の形の一意性は要求せず、解が表す範囲で比べる。決定 5 に従い、公開される主型は具体化の上方閉包を表す。健全性には具体化が少なくとも一つあり、全具体化が宣言的に型付けできることが要る。完全性は型付けできる式での失敗を禁じ、主型性は実際に返した同じ scheme ですべての宣言的な型を覆うことを求める。制約の保存でこれらの証明義務が消えるわけではない。[仕様 §10.26.5 決定 2・5](../../../spec/10-inference-core.md#L937-L979)
- **Q5 失敗。** 入口の既定値は `Except InferError Scheme`、失敗は `untypable` 一種類とする。決定 1 の再開は入口の計算に含める。求解の保留や探索打ち切りを型エラーとして返す経路は設けない。[仕様 §10.26.5 決定 1](../../../spec/10-inference-core.md#L921-L935)
- **Q6 値制限と捕捉。** 構文上の値の `my` だけを一般化できる。値の右辺は使用ごとに具体化し直せるが、外から捕捉した単相型は共有する。計算する右辺は一つの型を共有し、どちらの右辺も未使用であっても型検査する。決定 4 が effect 付き let の捕捉行と新鮮な行について定める共有と求解の境界は、この核では捕捉型と局所の型変数の区別に対応する。入口が scheme を返すこと自体は、計算する右辺の一般化を許可しない。[仕様 §4.7](../../../spec/04-types.md#L251-L259)・[§10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§10.26.5 決定 4](../../../spec/10-inference-core.md#L963-L971)
- **Q7 入力環境と重複 field。** 名前解決後の束縛位置、有限の署名表、enum 宣言表を受け取る。通常の record literal でも同名 field は書ける。先に書いた field が見え、隠れる側の式も型検査され、実行時には書いた順で評価される。現在のパーサは各項目を順に構文木へ残す。保存タグ `archive/proof-sprint-2026-11-04` の `crates/yu-hir/src/module/local_source.rs` にある旧 resolver は、`record_fields` と brace の lower で全項目を順序どおり保持し、回帰例 `{ width: outer, width: {} }` でも両方を保持する。現ブランチにはその Rust resolver はない。[仕様 §4.3](../../../spec/04-types.md#L76-L109)・[§10.26.5](../../../spec/10-inference-core.md#L921-L925)・[パーサの brace 項目](../../../crates/yu-syntax/src/statement.rs#L1450-L1538)
- **Q8 不変区間と引き算。** 型引数なしの核で始めるため不変区間は保留し、行の引き算は effect のスケッチに置く。effect の段階では決定 3 に従い、未確定の family 型引数を一般化し、同じ中心を参照する型と行で量化変数を共有する。[仕様 §10.3.1–10.3.3](../../../spec/10-inference-core.md#L42-L87)・[§10.26.5 決定 3](../../../spec/10-inference-core.md#L951-L961)

### 利用者に聞くこと

今回の範囲ではなし。

## (e) 証明と実装のリスク

- **部分型付けの意味と仕様との差。** `S ≤ T` は、任意の観測深さと要求環境について、`T` が通る検査を `S` もすべて通ることをいう。検査は、たとえば「この field が読める」「この引数を受け取れる」「この結果の検査に通る」である。`never` はすべての検査を通り、`any` は自明な検査だけを通る。関数の入力は反変、出力は共変。同じ enum かは宣言 ID で比べる。record は要求された field を持てばよく、同名は先頭だけを観測する。tail の意味的同値は保たれ、`{} | never` と `{}` は置換できる。これらは仕様の要求ベースの順序・関数の変性・record 幅と整合する。差は、`Ty` に極性検査がなく、負位置の union や rigid でない要求側の record tail、record 以外の tail まで値として組み立てられること。また、比較は純粋核に構文のない role・optional field・マスクの観測も含む。仕様の純粋な比較との双方向の対応は未証明である。[仕様 §4.1](../../../spec/04-types.md#L14-L27)・[§4.3](../../../spec/04-types.md#L91-L109)・[§4.7b](../../../spec/04-types.md#L286-L307)・[§10.2](../../../spec/10-inference-core.md#L23-L40)・[観測の定義](../../../lean/Yulang/CommonNominalFullDemand.lean#L52-L190)・[record の合同性](../../../lean/Yulang/CommonNominalFullFiniteConstructors.lean#L185-L189)
- **Q3 有限型での充足可能性。** この `Subtype` に対する任意の有限個の制約について、有限の閉じた型の代入が存在するかを決定する手続きは、今回の調査では確認できていない。閉じた型同士を比較できても、代入先の型の深さに上限がない。実際、与えられた境界をそのまま持ち、本体が `unit` の署名を環境の先頭に置くと、`.var 0` が型付けできることと、その境界が充足可能であることは同値になる。したがって外部署名を含む完全性には、推論器が生成する形だけを解く手続きでは足りない。MLsub の biunification と Simple-sub の境界伝播は出発点になるが、それぞれの型順序を使い、再帰型を認める。たとえば `a ≤ unit -> a` と `unit -> a ≤ a` には展開可能な再帰型 `μa. unit -> a` がある。今の順序で有限型がこの相互部分型を満たすなら、任意回数だけ関数の返り値をたどった存在検査には通り、その先を `int` と見なす検査には通らないはずである。有限木では十分深い二つの検査は同じ答えになるので、そのような有限型はない。有限解の存在を保存する求解と終了の証明が要る。[仕様 §10.26.5](../../../spec/10-inference-core.md#L921-L937)・[MLsub §§2・5](https://doi.org/10.1145/3009837.3009882)・[Simple-sub §§3.2–3.4・5.1](https://doi.org/10.1145/3409006)
- **再帰型と自己適用。** Simple-sub は必要に応じて再帰型を推論する。一方、`\x -> x x` 自体はこの有限型の核でも成功しなければならない。`x : int & (int -> bool)` を置けば、一方の出現を `int -> bool`、もう一方を `int` として使え、全体に `(int & (int -> bool)) -> bool` が付く。自己適用や循環する境界を一律に拒否すると、この例で完全性を破る。また、この具体例一つを返すだけでは、主型性に必要な他の型を覆えない。たとえば `a ≤ a -> b` を保った `a -> b` は、有限の代入でこの型付けを表せる。再帰型でしか得られない型付けは、この有限型に関する完全性・主型性の量化の外にある。[Simple-sub §§2.3.2–2.3.3・3.4](https://doi.org/10.1145/3409006)
- **分配束と主型性。** `ProducerLe` の相互部分型で同一視すると分配束になる。各検査について union は両方が通る場合、intersection は少なくとも一方が通る場合に通る。比較は各検査についての逆向きの包含なので、それぞれ最小上界・最大下界になり、論理の `∧` と `∨` の分配則が成り立つ。ただし MLsub の関数の等式までは保存されない。たとえば `(int -> unit) & (bool -> unit)` は `(int | bool) -> unit` の部分型にならない。要求に `int | bool` 全体を引数として渡せるか問うと、右辺は通るが左辺のどちらの関数も通らない。さらに負位置の union と正位置の intersection を許すため、MLsub の極性を使う制約分解をそのまま適用できない。[束の比較則](../../../lean/Yulang/CommonNominalFullFiniteConstructors.lean#L131-L163)・[引数の観測](../../../lean/Yulang/CommonNominalFullDemand.lean#L108-L131)・[MLsub 図 3・§§3.3・5.3](https://doi.org/10.1145/3009837.3009882)
- **主型を得るための残りの証明。** 極性を課さないことだけで、境界付き scheme による主型性が失われるとはいえない。各部分式の型を変数にして型付け規則を包含制約へ写し、値の let の右辺を捕捉環境のまま使用ごとに展開すれば、型付けの全結果を一つの scheme に表せる見込みがある。値の単相 let の導出は、各参照で同じ右辺型を選ぶ一般化経路に含められる。平らな `case` では constructor arm があれば入力の enum ID が決まり、網羅性は arm と宣言表で調べられる。意図した生成器と型付けの双方向の対応、有限充足可能性の判定は未証明であり、分配性だけで固定した主型性が成立するとはいえない。[仕様 §10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§10.26.5 決定 5](../../../spec/10-inference-core.md#L973-L979)

## (f) 固定ファイルの監査と反証の扱い

所有者は承認コミットと固定ファイル二つの SHA-256 を記録する。この草案の `sha256sum` は次のとおり。

```text
aaaba976fa315f66a75b72d7baffa157c306a93c61232145cb3f69e72b5a2328  lean/Yulang/Goal/Spec.lean
eb8e3bf31a780115617bdd1aa6bf2dbcd3a961a232dcf9481aebed70a83da64d  lean/Yulang/Goal/Main.lean
```

1. 作業前後に `sha256sum lean/Yulang/Goal/Spec.lean lean/Yulang/Goal/Main.lean` を実行し、承認コミットとの差分を確認する。`Spec.lean` は全文を固定し、取り込む Lean の依存先も承認版と照合する。`Main.lean` の初期ハッシュは草案の基準値であり、証明を入れると変わる。ここは `:=` より前の定理文を文字単位で比較し、変更が証明項に限られることを差分で確かめる。証明者は `Impl.lean` と必要な補助ファイルを書ける。
2. `#print axioms Yulang.Goal.Impl.infer` に `Classical.choice` と `sorryAx` が出ないことを確認する。型付け可能性を判定する計算経路に `Classical.choice` または `Classical.propDecidable` を使う実装は退ける。`Impl.infer` が `noncomputable` として登録されていないことは `Lean.isNoncomputable` で確認し、呼び出す計算も Lean の通常の終了検査を通ることを確認する。定理の証明には古典論理を使ってよい。
3. `lean/` で `lake build Yulang.Goal.Spec Yulang.Goal.Impl Yulang.Goal.Main Yulang.Goal.Smoke` を実行する。`Smoke.lean` の `#eval` が実際に推論を実行できることを確認する。現段階の仮実装はどの入力も `untypable` を返す。定理を証明した後は `#print axioms Yulang.Goal.main` で `sorryAx` が消えていることも確認する。

Lean 4.35.0 では上の四つの対象をビルドし、各ソースを `lake env lean --trust=0 -DwarningAsError=true` でも検査した。`Main.lean` では仮の証明項に対する `sorry` の警告だけを抑えている。公理の監査結果は以下のとおり。

| 宣言 | `#print axioms` |
| --- | --- |
| `Subtype`、`Typing`、`Sound`、`Complete`、`Principal` | `propext`、`Quot.sound` |
| `Impl.infer` | なし。`Lean.isNoncomputable` は `false` |
| `main` | `propext`、`sorryAx`、`Quot.sound` |

固定した定理が偽だと考えた場合の約束は以下のとおり。

1. 証明者は定理を書き換えない。弱める、分割する、対象や量化の範囲を変えることも不可。
2. 証明者が置き換えの命題を追加することは不可。
3. 反証として数えるのは、固定した文そのものに対する、Lean カーネルが検査した反例だけ。具体的な式と環境を出し、どの `infer` でもその定理が破れるか、実装した特定の `infer` で破れることを証明する。後者が示すのはその実装の失敗である。内部表現に収まらないことだけでは反証にならない。
4. 反例は所有者に報告し、残る `sorry` の作業を続ける。固定ファイルを改めるのは所有者だけ。
