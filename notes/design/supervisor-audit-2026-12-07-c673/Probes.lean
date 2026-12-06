import Fixtures

/-!
# 元 AST の改変対照

拒否は実行の空リストと、全割当てに対する宣言的判断の不成立で検査する。
受理した場合は元の位置における具体化まで比較する。
-/

namespace SupervisorAudit.C673
open Dots.I139.C673
open Yulang.Common (Row rowEmpty rowLe)

private def withReceiver (tree : ModuleTree) : Ast :=
  {relay with modules := withTrees tree (nominalTree [runField]) (familyTree flip [coin])}

private def withFields (fields : List FieldDecl) : Ast :=
  {relay with
    modules := withTrees (receiverTree receiver) (nominalTree fields) (familyTree flip [coin])}

private def withFamily (tree : ModuleTree) : Ast :=
  {relay with modules := withTrees (receiverTree receiver) (nominalTree [runField]) tree}

private def withBody (a : Ast) (body : Body) : Ast :=
  {a with call := {a.call with argument := {a.call.argument with body}}}

private def missingReceiver : Ast := {relay with call := {relay.call with receiverName := "missing"}}
private def hiddenReceiver : Ast :=
  withReceiver (.moduleNode "closed" false (receiverTree receiver))
private def duplicateField : Ast := withFields [runField, runField]
private def wrongFormal : Ast := withFields [{runField with signature := .monoUnitBool "'wrong"}]
private def missingBinder : Ast :=
  {relay with call := {relay.call with argument := {relay.call.argument with row := "'phantom"}}}
private def missingUpperBinder : Ast :=
  withReceiver (receiverTree {receiver with parameterRow := .named "'absent"})
private def duplicateBinder : Ast :=
  {relay with rowDeclarations := relay.rowDeclarations ++ [⟨"'unused"⟩]}
private def pureExpected : Ast := withReceiver (receiverTree {receiver with parameterRow := .empty})
private def unknownOperation : Ast := withBody relay (.perform flip "toss")
private def unknownFamily : Ast := withBody relay (.perform 81 "coin")
private def hiddenOperation : Ast := withFamily (familyTree flip [{coin with visible := false}])
private def wrongOperationType : Ast := withFamily (familyTree flip [{coin with signature := .other}])
private def hiddenFamily : Ast := withFamily (.moduleNode "closed" false (familyTree flip [coin]))

/-- 拒否の対照はすべて宣言または呼び出しそのものを変更する。 -/
def rejectedCases : List Ast :=
  [missingReceiver, hiddenReceiver, duplicateField, wrongFormal, missingBinder,
   missingUpperBinder, duplicateBinder, pureExpected, unknownOperation, unknownFamily,
   hiddenOperation, wrongOperationType, hiddenFamily]

/-- 指定した各 AST について実行結果は空。 -/
theorem rejectsAllExecutions : ∀ a ∈ rejectedCases, run a = [] := by
  simp only [rejectedCases, List.mem_cons, List.not_mem_nil, or_false]
  intro a h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- 拒否した各 AST はどの元割当てでも宣言的判断を満たさない。 -/
theorem rejectsAllAssignments (a : Ast) (h : a ∈ rejectedCases) (r : Positions a → Row) :
    ¬ meaning a r := rejectedMeaning a (rejectsAllExecutions a h) r

/-- 宣言を 3 個のまま保つと、0 始まりの位置 3 は作れない。 -/
theorem noFourthPosition (i : Positions relay) : i.val ≠ 3 :=
  Nat.ne_of_lt i.isLt

private def extraField : FieldDecl := ⟨"inspect", true, .other⟩
private def withExtraField : Ast := withFields [extraField, runField]
private def withHiddenTwin : Ast := withFields [runField, {runField with visible := false}]
private def withUnrelated : Ast :=
  {relay with
    modules := .beside (.leaf true (.receiver {receiver with name := "other"})) relay.modules}

/-- 別名 field を加えても選ばれる run は同じ。 -/
theorem differentNameKeepsField :
    fieldMatches (nominal [extraField, runField]) "run" = [runField] := by decide

/-- 別名 field・隠れた同名 field・無関係な署名は返却スキームを変えない。 -/
theorem inertChangesKeepSchemes :
    run withExtraField = run relay ∧ run withHiddenTwin = run relay ∧
      run withUnrelated = run relay :=
  ⟨rfl, rfl, rfl⟩

/-- 別名 field の追加は任意の元割当てについて宣言的な意味を保つ。 -/
theorem extraFieldKeepsAllRows (r : Positions relay → Row) :
    meaning withExtraField r ↔ meaning relay r := by
  rw [all_rows withExtraField r, all_rows relay r, inertChangesKeepSchemes.1]
  rfl

/-- 空上限があっても純粋な本体は受理され、未使用の行は任意のまま。 -/
theorem literalWithEmptyBound (r : Row) :
    ∃ s ∈ run (withBody pureExpected .truth),
      ∃ p : Positions relay → Row, s.instantiate p =
        (fun i => if i = actual then rowEmpty else r) := by
  apply (all_rows (withBody pureExpected .truth) _).mp
  apply (meaningAt (a := withBody pureExpected .truth) (d := ⟨actual, .empty, none⟩)
    (by decide) _).mpr
  simp [UpperHolds, EffectHolds, rowLe]

/-- 実側が広く、期待側が `flip` だけの割当ては意味も具体化も得ない。 -/
theorem reversedContainmentRejects :
    let r : Positions relay → Row := fun i => if i = actual then upperRow else actualRow
    ¬ meaning relay r ∧
      ¬ (∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = r) := by
  intro r
  have rejects : ¬ meaning relay r := by
    intro good
    have inclusion := ((meaningAt (d := ⟨actual, .named upper, some flipHead⟩)
      (by decide) _).mp good).1
    have wrong := inclusion otherHead (by change upperRow otherHead; exact Or.inr rfl)
    change actualRow otherHead at wrong
    exact (by decide : otherHead ≠ flipHead) wrong
  exact ⟨rejects, fun witness => rejects ((all_rows relay r).mpr witness)⟩

private def shared : Ast := withReceiver (receiverTree {receiver with parameterRow := .named "'actual"})

/-- 同じ binder が実側と期待側に現れるときは、族の所属だけが必要になる。 -/
theorem sharedBinderSolution (r : Positions shared → Row) :
    (∃ s ∈ run shared, ∃ p : Positions shared → Row, s.instantiate p = r) ↔ r actual flipHead := by
  rw [← all_rows shared r,
    meaningAt (a := shared) (d := ⟨actual, .named actual, some flipHead⟩) (by decide)]
  simp [UpperHolds, EffectHolds, rowLe]

private def twoOperations : Ast := withFamily (familyTree flip [coin, {coin with name := "toss"}])

/-- 同じ family の別 operation を呼んでも要求される head は同じ。 -/
theorem sameFamilySameHead :
    run (withBody twoOperations (.perform flip "toss")) = run relay := rfl

private def reordered : Ast :=
  {relay with rowDeclarations := [⟨"'upper"⟩, ⟨"'actual"⟩, ⟨"'unused"⟩]}

private def swap (i : Positions reordered) : Positions relay :=
  if i.val = 0 then upper else if i.val = 1 then actual else unused

/-- 交換した位置を元の順序へ戻すと各宣言名が保存される。 -/
theorem reorderKeepsNames : ∀ i : Positions reordered, nameAt reordered i = nameAt relay (swap i) :=
  by decide

/-- 順序が変わると位置も入れ替わる。全割当てに対し具体化を移送する。 -/
theorem reorderAllSolutions (r : Positions relay → Row) :
    (∃ s ∈ run reordered, ∃ p : Positions reordered → Row, s.instantiate p = r ∘ swap) ↔
    (∃ s ∈ run relay, ∃ p : Positions relay → Row, s.instantiate p = r) := by
  rw [← all_rows reordered (r ∘ swap), ← all_rows relay r]
  rw [meaningAt (a := reordered) (d := ⟨upper, .named actual, some flipHead⟩) (by decide),
      meaningAt (a := relay) (d := ⟨actual, .named upper, some flipHead⟩) (by decide)]
  rfl

/-!
## 独立性と名前解決の境界

可視性の関係 `VisibleAt` は別に定義されている。固定した判断の照合先は
実行側と同じ平坦化関数から得られることを、定義等号で検査する。
-/

/-- 宣言的な受け手・名目型の照合は、定義を展開すると実行側の同じ走査を使う。 -/
theorem headerUsesExecutableTraversal (a : Ast) (r : ReceiverDecl) :
    Header a r ↔
      UniqueHit (fun d => d.name = a.call.receiverName)
        ((visibleDecls a.modules).filterMap (fun
          | .receiver d => some d
          | _ => none)) r ∧
      r.parameterNominal = a.call.argument.nominal ∧
      ∃ n f, UniqueHit (fun d => d.name = r.parameterNominal)
        ((visibleDecls a.modules).filterMap (fun
          | .nominal d => some d
          | _ => none)) n ∧
        UniqueHit (fun d => d.visible = true ∧ d.name = a.call.fieldName) n.fields f ∧
        f.signature = .monoUnitBool n.formal.name :=
  Iff.rfl

/-- 宣言的な族の照合も、定義を展開すると実行側の同じ走査を使う。 -/
theorem operationUsesExecutableTraversal (a : Ast) (sy : Nat) (op : String) (h) :
    HeadDeclared a (.perform sy op) h ↔
      ∃ f o, UniqueHit (fun d => d.symbol = sy)
        ((visibleDecls a.modules).filterMap (fun
          | .family d => some d
          | _ => none)) f ∧
        UniqueHit (fun d => d.visible = true ∧ d.name = op) f.operations o ∧
        o.signature = .monoPureUnitBool ∧ h = some (f.symbol, []) :=
  Iff.rfl

private def earlierReceiver : ReceiverDecl := {receiver with parameterRow := .empty}

private def sameScopeRebinding : Ast :=
  withReceiver (.moduleNode "clients" true
    (.beside (.leaf true (.receiver earlierReceiver)) (.leaf true (.receiver receiver))))

/-- 後の署名だけなら通る呼び出しを、同じ scope に先の同名署名があると拒否する。 -/
theorem sameScopeRebindingRejects :
    run sameScopeRebinding = [] ∧ meaning relay rows :=
  ⟨by decide, relayMeaning⟩

private def hiddenFamilyTwin : Ast :=
  withFamily (.beside (familyTree flip [coin])
    (.moduleNode "closed" false (.moduleNode "inner" true
      (familyTree flip [{coin with signature := .other}]))))

/-- 不可視の枝にある同名 operation は可視の一意性を壊さない。 -/
theorem hiddenFamilyTwinKeepsSolutions : run hiddenFamilyTwin = run relay := rfl

private def familiesInSiblings (right : Nat) : Ast :=
  withFamily (.beside (.moduleNode "left" true (familyTree flip [coin]))
    (.moduleNode "right" true (familyTree right [coin])))

/-- 別 module でも同じ族トークンの可視宣言が二つあると拒否する。 -/
theorem sameTokenAcrossModulesRejects : run (familiesInSiblings flip) = [] := by decide

/-- 二つの木の経路をそのままに、数値トークンの一致だけで要求する head が変わる。 -/
theorem suppliedTokenDeterminesFamily :
    headCheck (familiesInSiblings 18) (.perform flip "coin") = some (some flipHead) ∧
    headCheck (familiesInSiblings 18) (.perform 18 "coin") = some (some otherHead) := by decide

/-- 受け手を囲む可視 module の名前を替えても返却スキームは同じ。 -/
theorem ignoresNamesOfModuleAncestors :
    run (withReceiver (.moduleNode "unrelated" true (.leaf true (.receiver receiver)))) =
      run relay := rfl

#print axioms Dots.I139.C673.all_rows
#print axioms relayComplete
#print axioms relaySound
#print axioms rejectsAllAssignments
#print axioms literalWithEmptyBound
#print axioms reversedContainmentRejects
#print axioms sharedBinderSolution
#print axioms reorderAllSolutions
#print axioms headerUsesExecutableTraversal
#print axioms operationUsesExecutableTraversal
#print axioms sameScopeRebindingRejects
#print axioms suppliedTokenDeterminesFamily

end SupervisorAudit.C673
