# Standalone `impl` declaration shell

## 1. 権限と対象範囲

このページは、`syntax-v0`のstandalone `ImplDeclaration` shellを定める。
Impl current-Item recovery recordとAuthoritativeな`IMD-G`、`IMD-J`、`IMD-T`、`IMD-R`が統治する。
type-attached tail、companion、member semantics、conformance、lowering、resolution、inference、formattingは対象外である。

## 2. 受理する構文

```text
ImplDeclaration := [ VisibilityKw Gimpl+ ] ImplKw Gimpl-head RequiredTypeExpression(Impl::Head) ImplAfterHead
VisibilityKw := MyKw | OurKw | PubKw
ImplKw := exact maximal word "impl"
ImplAfterHead := [ ImplDescription ] ( ImplBody | BodylessEnd ) | WhereClause ImplColonBody
ImplDescription := DescriptionColon G0* RequiredTypeExpression(Impl::Description)
ImplBody := BracedStatementBlockExpression | ImplColonBody
BodylessEnd := Semicolon | dedent or same-indent newline | EOF
WhereClause := "where" WhereGoal { "," WhereGoal }
WhereGoal := TypeExpression [ ":" TypeExpression ]
ImplColonBody := BodyColon G0* RequiredCanonicalStatement(Impl::Body) [ InlineTerminalSemicolon ] | BodyColon Gimpl-indent IndentedStatementBlock(Impl::IndentedStatement)
G0* := physical newlineを含まないmaximal trivia
Gimpl-indent := declaration baseよりstrictly deeperなindentへ続くnon-empty continuation trivia
```

`RequiredTypeExpression`は[TypeExpressionの参照](../types/type-expression-core.md)のfull required type productionを使う。
`RequiredCanonicalStatement`は名前付きcanonical `Statement` productionを使う。

## 3. 受理、phase selection、境界

exact bareまたはvisibility-ledの`impl`がこの宣言を選ぶ。
`implFoo`、`implement`、`my_impl`は分割しない。
headの後のfirst bare colonは、その後のtriviaにphysical newlineがない場合だけdescription colonである。
descriptionの後のcolonはbody colonである。
本体は`{`または本体の`:`で始まる。`;`、同じか浅い字下げへの改行、またはファイル末尾で本体なしの宣言が終わる。深い字下げへの改行はheadの続きを読む。
headと本体の`:`の間に`where`を置ける。本体をインデントで書く場合は、先頭にも`where`を置ける。制約は`R T`、`T: R`、`Z`の形をコンマで区切って並べる。

## 4. Source-order Rowan schema

```text
ImplDeclaration := [ VisibilityKw Trivia ] ImplKw Trivia TypeExpression [ ImplDescription | WhereClause ] [ Semicolon | BracedStatementBlockExpression | Colon ( Statement [ Semicolon ] | IndentedStatementBlock ) ]
ImplDescription := Colon Trivia TypeExpression
```

宣言はheadを1個持つ。headの後のdescription、`WhereClause`、本体、終端の`;`は、書かれた形に応じて直接の子になる。

## 5. Recovery CST

absent headは`Missing(Impl::Head)`であり、body introducerへcascadeしない。
accepted description colonの後のmissing descriptionは`Missing(Impl::Description)`であり、same-causeのbody recoveryを作らない。
本体の開始記号や本体なしの終端を要する位置では、欠けていれば`Missing(Impl::BodyIntroducer)`になる。
accepted body colonの後のabsent inline bodyは`Missing(Impl::Body)`である。
acceptedまたはretried headまたはdescription contentが始まった後のmalformed nested contentはTypeExpression ownerに残り、bracedとindented recoveryはselected child nodeに残る。

```xml
<ImplDeclaration><ImplKw text="impl" /><Whitespace text=" " /><TypeExpression><Identifier text="T" /></TypeExpression></ImplDeclaration>
```

initial malformed head runは、`ImplDeclaration`に直接置く`Error+`である。
initial malformed description runは、`ImplDescription`に直接置く。
`TypeExpression`はacceptedまたはretried contentにだけ置く。

```xml
<ImplDeclaration><ImplKw text="impl" /><Whitespace text=" " /><Error text="@" /><Semicolon text=";" /></ImplDeclaration>
```

## 6. SourceとCSTの例

`impl int: Eq;`は本体なしの宣言で、descriptionと終端の`;`を持つ。

```xml
<ImplDeclaration><ImplKw text="impl" /><Whitespace text=" " /><TypeExpression><Identifier text="int" /></TypeExpression><ImplDescription><Colon text=":" /><Whitespace text=" " /><TypeExpression><Identifier text="Eq" /></TypeExpression></ImplDescription><Semicolon text=";" /></ImplDeclaration>
```

## 7. 構成と非対象

headとdescriptionはordinary full TypeExpression grammarを保つ。
bodyはcanonical statementとexisting statement blockを使う。
`via`はImpl keywordではない。
[bare nominal `type` declaration form](bare-nominal-type.md)と[回復のtopology](../conventions/recovery-error-invalid-topology.md)を参照する。
