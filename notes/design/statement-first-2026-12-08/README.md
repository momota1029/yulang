# 型推論で証明する三つの約束

状態は**レビュー用の草案**（2026-12-08）。[Spec.lean](../../../goal/Goal/Spec.lean) の型・型付け規則・三つの述語と、[Main.lean](../../../goal/Goal/Main.lean) を固定する。[Impl.lean](../../../goal/Goal/Impl.lean) は証明者が実装する。[Effects.lean](../../../goal/Goal/Effects.lean) は将来の effect 付き推論の下書きで、今回の固定の対象外とする。

## (a) 三つの定理

### 1. 健全性

推論が成功したら、返った型のひな形から具体的な型を一つ以上作れる。作れる型はすべて、同じ環境で型付けの規則から導ける。たとえばこの関数には `int -> int` と `bool -> bool` が付く。

```yulang
\x -> x
```

### 2. 完全性

同じ環境で型を一つでも付けられる式なら、推論は成功する。下の `id` は使うたびに型を選べるので、二つの field には別々の型が付く。

```yulang
my id = \x -> x
{ n: id 1, b: id true }
```

### 3. 部分型付けまで含めた主型性

規則で付けられる型はすべて、推論が返したひな形を具体化し、部分型付けで広げて得られる。下の関数なら、たとえば `{x: int} -> int` を具体化し、`{x: int, y: bool} -> int` に広げられる。

```yulang
\r -> r.x
```


## (b) 今回の範囲

- 名前解決を済ませた式を受け取る。変数、ラムダ、関数適用、非再帰の `my`、整数・真偽値・unit、必須 field の record と field access が入る。`my` は構文上の値のときに一般化できる。外から捕まえた単相の型は各使用箇所で共有する。
- 通常の `enum` は型引数なしに限る。constructor は値として取り出せて、引数が複数なら一つずつ渡せる。`case` は一つの enum の constructor を、引数位置の名前や `_` と合わせて照合できる。裸の名前や `_` で残りも受けられる。すべての腕を検査し、一つの結果型に広げる。腕の順序は構文に残す。
- 型は有限木とする。`never`、`any`、関数、必須 field の record、型引数なしの enum を扱う。union は正の位置、intersection は負の位置に置く。tuple、型引数付きの enum・list、再帰型、再帰する `my`、record の spread・省略可能な field、入れ子の pattern・guard・literal pattern、polymorphic variant、式の注釈の処理、role、method、cast、effect・operation・handler は今回の対象外。
- 次の `case` は二つの constructor を覆い、結果は `int` になる。型を決める時点では、`answer::some 1` にも enum 全体の型 `answer` を使う。[仕様 §4.5](../../../spec/04-types.md#L160-L210)・[§3.7](../../../spec/03-expressions.md#L227-L268)・[§3b.4](../../../spec/03b-patterns.md#L98-L125)

```yulang
enum answer = none | some int
case answer::some 1:
    answer::none -> 0
    answer::some n -> n
```

## (c) 元にした定義と今回書いた定義

型付けは Simple-sub の宣言的規則を出発点とする。関数の引数を一つの型として扱い、適用で引数を関数の要求に合わせ、部分型付けで結果を広げる。推論の入口は Simple-sub の `typeTerm` と同様に環境と式だけを受け取り、上下の型の境界を扱って型のひな形か型エラーを返す。MLsub と Simple-sub の主型性はそれぞれの体系についての結果であり、この草案では yulang の規則も合わせて証明する必要がある。[Parreaux, ICFP 2020, §§3, 5.2–5.3](https://doi.org/10.1145/3409006)・[Dolan と Mycroft, POPL 2017, §§3–5](https://doi.org/10.1145/3009837.3009882)

- **純粋な型の比較。** `Ty` の添字で正負を分ける。関数の入力だけ極性を反転し、record の field は外側の極性を保つ。型付け側は要求を添字付きの型で受け取れるので、各規則で整形式性を証明する前提を足す必要がない。関数適用では引数が要求を満たすことを検査し、ラムダの本体では引数の要求が保証する型を使える。[仕様 §4.7b](../../../spec/04-types.md#L286-L307)
- **既存の規則を移した箇所。** [`Core.Expr`](../../../lean/Yulang/CoreExpr.lean) の、束縛位置を番号で参照する方法と腕の順序を引き継ぐ。元の構文には effect、cast、guard、default も入るので、今回の式・literal・pattern は別の小さな型にした。型付けの let は [`Inference.Typing`](../../../lean/Yulang/Inference.lean) に倣い、値の右辺はその定義時の環境で参照ごとに型付けし直す。計算する右辺は一つの型を全参照で共有する。未使用の右辺も型付けが要る。[`Core.Case.Typing`](../../../lean/Yulang/CoreCase.lean) からは型付けと網羅性をそれぞれ前提にする形を取り、今回の constructor の範囲に絞った。[仕様 §4.7](../../../spec/04-types.md#L251-L284)・[§10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§3.7](../../../spec/03-expressions.md#L227-L268)
- **新しく書いた定義。** 式と型の範囲、有限の環境と enum 宣言表、独立な `Typing`、型のひな形 `Scheme` と具体化を定義した。ひな形には型変数、型の上下関係を表す有限個の条件、結果の型を持たせる。これは Simple-sub が内部で追跡する境界を型のひな形として残す案で、条件付きの型という点では HM(X) に沿う。返却時点で型が一つ以上作れることを保証し、残す条件は具体化の意味に含める。型の条件が同じ型の集合を表せばよく、内部表現の一致は求めない。[Odersky・Sulzmann・Wehr, HM(X), 1999](https://graphsearch.epfl.ch/en/publication/5d9b1378-f5c5-43f5-9e76-b356c94e635a)・[仕様 §10.26.5](../../../spec/10-inference-core.md#L921-L979)
- `Impl.infer : Env → Expr → Except InferError Scheme` は、Lean が終了を検査する計算可能な関数とする。呼び出し側は候補・制約・探索上限を渡さない。入口が最後の求解まで受け持ち、成功は具体化を少なくとも一つ持つ scheme に限る。未解決の義務を持ち越す場合は内部で明示して再開する。今回の公開結果は、具体化に部分型付けを適用して得られる型の範囲を表す。[仕様 §10.26.5 決定 1・5](../../../spec/10-inference-core.md#L921-L979)

### yulang が足した二つの仕組み

- **不変区間。** `list 'a` のように無限に入れ子になりうる型引数は不変とする。仕様の区間は下限と上限の組で、実際の引数を共有するときは別に名前（中心）を持ち、`下限 ≤ 中心 ≤ 上限` を満たす。たとえば `list int` と `list bool` をまとめるとき、引数だけを `int | bool` に広げても共通の上位型にはならない。外側の union を使えるので、この例だけで型全体の順序から合流が消えるわけではない。Simple-sub の共変・反変に沿う合流と主型化をそのまま使えるかが問題になる。effect のない式でもこの型を扱えば必要になる。今回は型引数のない enum に絞るので、三定理は現案のままでよい。追加時は型の文法と `Instance` を拡張し、中心を共有する具体化について同じ三つの量化で成立するかを調べる。[仕様 §6.5](../../../spec/06-roles.md#L402-L411)・[§10.3.1](../../../spec/10-inference-core.md#L44-L54)
- **effect 行の引き算。** `catch` では、見えていて payload 全体を覆う operation の出現だけを対象の行から引き、残りに各腕の effect を足す。同じ名前でも保護された出現は残り、shallow な継続には元の計算の行が残る。引く対象が決まっていれば行の和と両立するが、未知の行、保護、型引数の相関を含めた求解でもすべての解を保てるかは、Simple-sub の完全性や主型性からは分からない。引き算は [Effects.lean](../../../goal/Goal/Effects.lean) の handler の行に置いた。将来の健全性は、値の型と即時 effect 行の**組**を具体化し、その組を型付けで導ける形に変わる。純粋な核の定理に変更はない。[仕様 §5.2–5.5](../../../spec/05-effects.md#L39-L142)・[§10.3.1–10.3.3](../../../spec/10-inference-core.md#L42-L87)

## (d) 固定前の問いへの回答

### 決定済み（spec より）

- **Q1 範囲。** 初回は (b) の純粋核を採用する。型引数なしの通常の enum と、payload の位置に名前または `_` だけを置く平らな `case` から始める。型は有限木に限る。これは草案の範囲の既定値で、言語全体の enum や pattern を狭める決定ではない。[仕様 §4.5](../../../spec/04-types.md#L181-L210)・[§3b.4](../../../spec/03b-patterns.md#L98-L125)
- **Q2 網羅性。** 同じ nominal enum の全 constructor を列挙するか、残りを裸の名前か `_` で受ける。全 arm を型検査し、実行時は最初に合う arm を選ぶ。enum の constructor を直接書いてもその型は enum 全体なので、既知の式の tag 一つに網羅性を狭めない。複数の nominal enum を一つの constructor 照合で混ぜることは、この核の外に置く。[仕様 §3.7](../../../spec/03-expressions.md#L227-L266)・[§3b.4](../../../spec/03b-patterns.md#L98-L109)・[§4.5](../../../spec/04-types.md#L181-L201)
- **Q4 主型の表現。** 有限個の部分型制約を持つ scheme を返す。決定 2 に従い、制約の形の一意性は要求せず、解が表す範囲で比べる。決定 5 に従い、公開される主型は具体化の上方閉包を表す。健全性には具体化が少なくとも一つあり、全具体化が宣言的に型付けできることが要る。完全性は型付けできる式での失敗を禁じ、主型性は実際に返した同じ scheme ですべての宣言的な型を覆うことを求める。制約の保存でこれらの証明義務が消えるわけではない。[仕様 §10.26.5 決定 2・5](../../../spec/10-inference-core.md#L937-L979)
- **Q5 失敗。** 入口の既定値は `Except InferError Scheme`、失敗は `untypable` 一種類とする。決定 1 の再開は入口の計算に含める。求解の保留や探索打ち切りを型エラーとして返す経路は設けない。[仕様 §10.26.5 決定 1](../../../spec/10-inference-core.md#L921-L935)
- **Q6 値制限と捕捉。** 構文上の値の `my` だけを一般化できる。値の右辺は使用ごとに具体化し直せるが、外から捕捉した単相型は共有する。計算する右辺は一つの型を共有し、どちらの右辺も未使用であっても型検査する。決定 4 が effect 付き let の捕捉行と新鮮な行について定める共有と求解の境界は、この核では捕捉型と局所の型変数の区別に対応する。入口が scheme を返すこと自体は、計算する右辺の一般化を許可しない。[仕様 §4.7](../../../spec/04-types.md#L251-L259)・[§10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§10.26.5 決定 4](../../../spec/10-inference-core.md#L963-L971)
- **Q7 入力環境と重複 field。** 名前解決後の束縛位置、有限の署名表、enum 宣言表を受け取る。通常の record literal でも同名 field は書ける。先に書いた field が見え、隠れる側の式も型検査され、実行時には書いた順で評価される。現在のパーサは各項目を順に構文木へ残す。保存タグ `archive/proof-sprint-2026-11-04` の `crates/yu-hir/src/module/local_source.rs` にある旧 resolver は、`record_fields` と brace の lower で全項目を順序どおり保持し、回帰例 `{ width: outer, width: {} }` でも両方を保持する。現ブランチにはその Rust resolver はない。[仕様 §4.3](../../../spec/04-types.md#L76-L109)・[§10.26.5](../../../spec/10-inference-core.md#L921-L925)・[パーサの brace 項目](../../../crates/yu-syntax/src/statement.rs#L1450-L1538)
- **Q8 不変区間と引き算。** 型引数なしの核で始めるため不変区間は保留し、行の引き算は effect のスケッチに置く。effect の段階では決定 3 に従い、未確定の family 型引数を一般化し、同じ中心を参照する型と行で量化変数を共有する。[仕様 §10.3.1–10.3.3](../../../spec/10-inference-core.md#L42-L87)・[§10.26.5 決定 3](../../../spec/10-inference-core.md#L951-L961)
- **極性と順序。** union は正の位置、intersection は負の位置に置く。作る側の順序は、純粋核の要求をどこまで満たすかで決まる。[仕様 §4.7b](../../../spec/04-types.md#L286-L307)
- **入力の署名。** 入力環境の署名は、この核で注釈に書ける形の本体と量化する型変数だけを持つ。境界は推論結果のひな形にだけ現れる。constructor の payload も閉じた注釈の形で宣言する。[仕様 §4.1](../../../spec/04-types.md#L14-L24)・[§4.8](../../../spec/04-types.md#L309-L313)

### 利用者に聞くこと

今回の範囲ではなし。有限の型で求解を終える手続きとその証明は (e) の課題として残る。

## (e) 証明と実装のリスク

- **キャストの拡張に対して保つ順序。** `S ≤ T` は、どのキャスト表でも、`T` がその表で満たす要求を `S` もすべて満たすことをいう。核では基本型と nominal の head の間の直接キャストを表す。期待する head と同じならそのまま通し、異なればその head へのキャストを要する。union ではすべてのメンバーが要求を満たさなければならない。利用側が `int → bool` を追加すると `int | bool` は `bool` の要求を満たすが、最上位型 `any` は満たさない。ライブラリを先に推論するときもこの違いを保つ。[仕様 §4.7b](../../../spec/04-types.md#L286-L307)・[§6.5](../../../spec/06-roles.md#L355-L365)

  核にキャスト宣言がないため、`Env` のフィールド構成はそのままとし、式の要求検査と scheme の要求境界では空のキャスト表を使う。部分型付けと、引数の要求から保証される型を読む比較は、すべてのキャスト表に対して成り立つことを求める。空の表だけで比較する求解では、主型性のために保つべき区別を失ったり、完全性の証明で使う部分型付けを誤って判定したりするおそれがある。変更後の順序で両定理は未証明である。role の扱いは保留する。union の複数のメンバーに同じ method がある呼び出しは曖昧エラーになる。[仕様 §6.4](../../../spec/06-roles.md#L319)

  旧定義の、role などを含まない optional field の単独観測は、この核の普通の record では、自明な payload なら record 自体の確認に、それ以外なら必須 field の確認に帰着する。他の型を含む旧定義との包含関係全体は証明していない。[仕様 §4.3](../../../spec/04-types.md#L91-L109)・[旧観測](../../../lean/Yulang/CommonNominalFullDemand.lean#L52-L122)
- **Q3 有限型での充足可能性。** 入力の `Signature` は境界を持たないため、境界を詰め込んだ署名を変数一つで参照して任意の充足可能性問題を渡す経路はなくなった。`infer` が引き受けるのは式から生じる義務である。型の合わない適用のように、生成される制約にも解がない場合がある。MLsub は極性つき制約を biunification で処理し、成功時は正負別の代入で制約を解き、失敗時は矛盾を報告する。Simple-sub も上下の境界を伝播して不整合を検出する。両者は再帰型も認めるため、それらの結果からこの核の有限の具体化が常に作れるとはいえない。生成される義務に有限解があるかを判定するか、同じことを保証する構成的な求解を示す必要がある。終了と、成功時の有限な具体化は未証明。[仕様 §10.26.5](../../../spec/10-inference-core.md#L921-L937)・[MLsub §§4.3–4.5](https://doi.org/10.1145/3009837.3009882)・[Simple-sub §§3.2–3.4・5.1](https://doi.org/10.1145/3409006)
- **自己適用。** `\x -> x x` には `(int & (int -> bool)) -> bool` が付く。外側の関数の入力が負の位置なので intersection を置ける。同じ引数の一方の使用は `int -> bool` として読み、他方は `int` の要求を満たす。Lean の例はこの導出を検査している。循環する境界を一律に拒否する求解では完全性を失い得る。再帰型でしか得られない型付けは固定した定理の量化の外にある。[Simple-sub §§2.3.2–2.3.3・3.4](https://doi.org/10.1145/3409006)
- **関数の等式。** 旧草案の `(int -> unit) & (bool -> unit)` と `(int | bool) -> unit` を作る側の型として比較する反例は組み立てられなくなった。前者は正の位置に intersection を置き、後者は負の位置に union を置くためである。後者を要求として読む場合、その引数は正の位置になるので union を置ける。この修正だけで MLsub の型等式や制約分解の正しさ全体が移るわけではない。[仕様 §4.7b](../../../spec/04-types.md#L286-L307)・[MLsub 図 3・§4.3](https://doi.org/10.1145/3009837.3009882)
- **主型を得るための残りの証明。** 各部分式の型を変数にして型付け規則を極性つきの制約へ写すのが出発点となる。値の `my` は右辺を捕捉環境のまま使用ごとに展開し、捕捉した単相型を共有する。平らな `case` の constructor arm では入力の enum ID が決まり、網羅性は arm と宣言表で調べられる。生成した義務と宣言的な導出を双方向に対応させ、返った一つのひな形がすべての導出を覆うことを示す必要がある。[仕様 §10.5.1](../../../spec/10-inference-core.md#L148-L166)・[§10.26.5 決定 5](../../../spec/10-inference-core.md#L973-L979)

## (f) 固定ファイルの監査と反証の扱い

- 旧 `lean/` は読み取り専用の参照資料とする。証明は `goal/` の自由ファイルにコピーできる。`goal/` のモジュールから `lean/` のモジュールを import することは禁止する。
- 固定の対象は `goal/Goal/Spec.lean`、`goal/Goal/Main.lean`、`goal/lakefile*`、`goal/lean-toolchain` の全文とする。変更できるのは所有者だけで、証明者は `Impl.lean` と自由ファイルで作業する。`main` の証明案も自由ファイルに書き、所有者に渡す。
- `Spec.lean` の依存先は Lean core と Std に限る。`Main.lean` は `Goal.Spec` と `Goal.Impl` を import する。
- 推論関数は計算可能とし、Lean の終了検査を通す。推論の計算経路で `Classical.choice`、`Classical.propDecidable`、`sorryAx` を使わない。定理の証明には古典論理を使ってよい。

作業前後にリポジトリのルートで `sha256sum goal/Goal/Spec.lean goal/Goal/Main.lean goal/lakefile* goal/lean-toolchain` を実行し、承認コミットと以下の SHA-256 に照合する。

```text
f0aa18598f61ffa80e0d92878eb6a5911d54c4a0e212e102c526f17b9bd13a67  goal/Goal/Spec.lean
34959130619e807f634377c047426a89b9ade95015b13451ac85793b9ac459e2  goal/Goal/Main.lean
f3c48418ad40260650ff678dbd4c37d8c5c8c15389a73bf221cc38644c133713  goal/lakefile.toml
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  goal/lean-toolchain
```

`goal/` で `lake build Goal.Spec Goal.Impl Goal.Main Goal.Smoke` を実行する。[検証コマンド](../../../goal/README.md#verification)で、`--trust=0 -DwarningAsError=true` を指定した直接検査、`#print axioms` による公理の監査、`Lean.isNoncomputable` による `Impl.infer` の検査、`Spec.lean` の推移的な依存先の検査を行う。依存先は Lean 4.35.0 のツールチェーン内の 653 モジュールだった。

`Smoke.lean` は自己適用の導出、極性に違反する型の拒否、キャストでの `any` と `int | bool` の区別、`never ≤ int | bool` と `int ≤ int | bool`、すべてのキャスト表で整数の要求に対する `any` の拒否を検査する。仮実装の四つの評価はいずれも `untypable` を返す。`Main.lean` の証明項には `sorry` が一つ残る。

| 宣言 | `#print axioms` |
| --- | --- |
| `Accepts`、`Subtype`、`Signature.Instance`、`Typing`、`Sound`、`Complete`、`Principal` | `propext` |
| `Impl.infer` | なし。`Lean.isNoncomputable` は `false` |
| `main` | `propext`、`sorryAx` |

固定した定理が偽だと考えた場合の約束は以下のとおり。

1. 証明者は定理を書き換えない。弱める、分割する、対象や量化の範囲を変えることも不可。
2. 証明者が置き換えの命題を追加することは不可。
3. 反証として数えるのは、固定した文そのものに対する、Lean カーネルが検査した反例だけ。具体的な式と環境を出し、どの `infer` でもその定理が破れるか、実装した特定の `infer` で破れることを証明する。後者が示すのはその実装の失敗である。内部表現に収まらないことだけでは反証にならない。
4. 反例は所有者に報告し、自由ファイルで証明の作業を続ける。固定ファイルを改めるのは所有者だけ。
