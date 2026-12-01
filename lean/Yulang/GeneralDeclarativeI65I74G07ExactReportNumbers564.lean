import Yulang.GeneralDeclarativeI65I74G07SharedReportSlots564

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
namespace ReportNumbers564
open Yulang.Roles (Term)
open GeneralDeclarationPatterns (Pattern)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open CommonRoleOutermostResolver (Tree Dictionary)
open Check408 (TypeWire Write Result)
open GeneralCandidateInspection (Primitive)

private theorem pairCode_eq564 {a b c d : Nat} :
    reportSlot564 a b = reportSlot564 c d ↔ a = c ∧ b = d :=
  ⟨fun h => Prod.mk.inj (reportSlot_inj564 a b c d h),by rintro ⟨rfl,rfl⟩; rfl⟩

private class Numeric564 (A : Type) where
  code : A → Nat
  exact : ∀ x y, code x = code y → x = y

private def number564 {A : Type} [Numeric564 A] (a : A) : Nat := Numeric564.code a

private theorem number_exact564 {A : Type} [Numeric564 A] {x y : A} :
    number564 x = number564 y → x = y := Numeric564.exact x y

private instance : Numeric564 Nat := ⟨id,fun _ _ h => h⟩

private instance {A B : Type} [Numeric564 A] [Numeric564 B] : Numeric564 (A × B) where
  code x := reportSlot564 (number564 x.1) (number564 x.2)
  exact _x _y h :=
    let e := pairCode_eq564.mp h
    Prod.ext (number_exact564 e.1) (number_exact564 e.2)

private def listNumber564 {A : Type} [Numeric564 A] : List A → Nat
  | [] => 0
  | x::xs => (reportSlot564 (number564 x) (listNumber564 xs)).succ

private theorem listNumber_exact564 {A : Type} [Numeric564 A] (xs ys : List A)
    (h : listNumber564 xs = listNumber564 ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listNumber564] at h ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp [listNumber564] at h
    | cons y ys =>
      have eq := pairCode_eq564.mp (Nat.succ.inj h)
      rw [number_exact564 eq.1, ih ys eq.2]

private instance {A : Type} [Numeric564 A] : Numeric564 (List A) :=
  ⟨listNumber564,listNumber_exact564⟩

private def baseNumber564 : Inference.Base → Nat
  | .int => 0
  | .str => 1
  | .bool => 2
  | .unit => 3

private theorem baseNumber_exact564 (x y : Inference.Base) (h : baseNumber564 x = baseNumber564 y) :
    x = y := by cases x <;> cases y <;> simp [baseNumber564] at h ⊢

private instance : Numeric564 Inference.Base := ⟨baseNumber564,baseNumber_exact564⟩

private def primitiveNumber564 : Primitive → Nat
  | .scalar b => reportSlot564 0 (number564 b)
  | .pair => reportSlot564 1 0
  | .emptyRecord => reportSlot564 2 0
  | .exactEmpty => reportSlot564 3 0

private theorem primitiveNumber_exact564 (x y : Primitive) (h : primitiveNumber564 x = primitiveNumber564 y) :
    x = y := by
  cases x <;> cases y <;> simp [primitiveNumber564,pairCode_eq564] at h ⊢
  exact number_exact564 h

private instance : Numeric564 Primitive := ⟨primitiveNumber564,primitiveNumber_exact564⟩

mutual
private def termNumber564 : Term → Nat
  | .var x0 => reportSlot564 0 (number564 x0)
  | .app x0 x1 => reportSlot564 1 (reportSlot564 (number564 x0) (termListNumber564 x1))
termination_by x => sizeOf x

private def termListNumber564 : List Term → Nat
  | [] => 0
  | x::xs => (reportSlot564 (termNumber564 x) (termListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem termNumber_exact564 (x y : Term) (h : termNumber564 x = termNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [termNumber564,pairCode_eq564] at h
  case var.var x0 y0 =>
    have e0 : x0 = y0 := number_exact564 h
    rw [e0]
  case app.app x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := termListNumber_exact564 x1 y1 h1
    rw [e0,e1]
termination_by sizeOf x

private theorem termListNumber_exact564 (xs ys : List Term) (h : termListNumber564 xs = termListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [termListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [termListNumber564] at h
    | cons y ys =>
      simp only [termListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [termNumber_exact564 x y eq.1, termListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 Term := ⟨termNumber564,termNumber_exact564⟩

mutual
private def patternNumber564 : Pattern → Nat
  | .var x0 => reportSlot564 0 (number564 x0)
  | .app x0 x1 => reportSlot564 1 (reportSlot564 (number564 x0) (patternListNumber564 x1))
  | .record x0 x1 x2 => reportSlot564 2 (reportSlot564 (number564 x0) (reportSlot564 (patternNumber564 x1) (patternNumber564 x2)))
  | .variant x0 x1 => reportSlot564 3 (reportSlot564 (number564 x0) (patternNumber564 x1))
  | .join x0 x1 => reportSlot564 4 (reportSlot564 (patternNumber564 x0) (patternNumber564 x1))
termination_by x => sizeOf x

private def patternListNumber564 : List Pattern → Nat
  | [] => 0
  | x::xs => (reportSlot564 (patternNumber564 x) (patternListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem patternNumber_exact564 (x y : Pattern) (h : patternNumber564 x = patternNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [patternNumber564,pairCode_eq564] at h
  case var.var x0 y0 =>
    have e0 : x0 = y0 := number_exact564 h
    rw [e0]
  case app.app x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := patternListNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case record.record x0 x1 x2 y0 y1 y2 =>
    rcases h with ⟨h0,h1,h2⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := patternNumber_exact564 x1 y1 h1
    have e2 : x2 = y2 := patternNumber_exact564 x2 y2 h2
    rw [e0,e1,e2]
  case variant.variant x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := patternNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case join.join x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := patternNumber_exact564 x0 y0 h0
    have e1 : x1 = y1 := patternNumber_exact564 x1 y1 h1
    rw [e0,e1]
termination_by sizeOf x

private theorem patternListNumber_exact564 (xs ys : List Pattern) (h : patternListNumber564 xs = patternListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [patternListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [patternListNumber564] at h
    | cons y ys =>
      simp only [patternListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [patternNumber_exact564 x y eq.1, patternListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 Pattern := ⟨patternNumber564,patternNumber_exact564⟩

mutual
private def exprNumber564 : Expr → Nat
  | .variable x0 => reportSlot564 0 (number564 x0)
  | .primitive x0 x1 => reportSlot564 1 (reportSlot564 (number564 x0) (exprListNumber564 x1))
  | .nominal x0 x1 => reportSlot564 2 (reportSlot564 (number564 x0) (exprListNumber564 x1))
  | .record x0 x1 x2 => reportSlot564 3 (reportSlot564 (number564 x0) (reportSlot564 (exprNumber564 x1) (exprNumber564 x2)))
  | .variant x0 x1 => reportSlot564 4 (reportSlot564 (number564 x0) (exprNumber564 x1))
  | .join x0 x1 => reportSlot564 5 (reportSlot564 (exprNumber564 x0) (exprNumber564 x1))
termination_by x => sizeOf x

private def exprListNumber564 : List Expr → Nat
  | [] => 0
  | x::xs => (reportSlot564 (exprNumber564 x) (exprListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem exprNumber_exact564 (x y : Expr) (h : exprNumber564 x = exprNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [exprNumber564,pairCode_eq564] at h
  case variable.variable x0 y0 =>
    have e0 : x0 = y0 := number_exact564 h
    rw [e0]
  case primitive.primitive x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := exprListNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case nominal.nominal x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := exprListNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case record.record x0 x1 x2 y0 y1 y2 =>
    rcases h with ⟨h0,h1,h2⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := exprNumber_exact564 x1 y1 h1
    have e2 : x2 = y2 := exprNumber_exact564 x2 y2 h2
    rw [e0,e1,e2]
  case variant.variant x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := exprNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case join.join x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := exprNumber_exact564 x0 y0 h0
    have e1 : x1 = y1 := exprNumber_exact564 x1 y1 h1
    rw [e0,e1]
termination_by sizeOf x

private theorem exprListNumber_exact564 (xs ys : List Expr) (h : exprListNumber564 xs = exprListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [exprListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [exprListNumber564] at h
    | cons y ys =>
      simp only [exprListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [exprNumber_exact564 x y eq.1, exprListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 Expr := ⟨exprNumber564,exprNumber_exact564⟩

mutual
private def treeNumber564 : Tree → Nat
  | .pending => reportSlot564 0 (0)
  | .selected x0 x1 => reportSlot564 1 (reportSlot564 (number564 x0) (treeListNumber564 x1))
  | .ambiguous => reportSlot564 2 (0)
  | .rejected => reportSlot564 3 (0)
termination_by x => sizeOf x

private def treeListNumber564 : List Tree → Nat
  | [] => 0
  | x::xs => (reportSlot564 (treeNumber564 x) (treeListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem treeNumber_exact564 (x y : Tree) (h : treeNumber564 x = treeNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [treeNumber564,pairCode_eq564] at h
  case pending.pending =>
    rfl
  case selected.selected x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := treeListNumber_exact564 x1 y1 h1
    rw [e0,e1]
  case ambiguous.ambiguous =>
    rfl
  case rejected.rejected =>
    rfl
termination_by sizeOf x

private theorem treeListNumber_exact564 (xs ys : List Tree) (h : treeListNumber564 xs = treeListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [treeListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [treeListNumber564] at h
    | cons y ys =>
      simp only [treeListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [treeNumber_exact564 x y eq.1, treeListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 Tree := ⟨treeNumber564,treeNumber_exact564⟩

mutual
private def dictNumber564 : Dictionary → Nat
  | .node x0 x1 => reportSlot564 0 (reportSlot564 (number564 x0) (dictListNumber564 x1))
termination_by x => sizeOf x

private def dictListNumber564 : List Dictionary → Nat
  | [] => 0
  | x::xs => (reportSlot564 (dictNumber564 x) (dictListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem dictNumber_exact564 (x y : Dictionary) (h : dictNumber564 x = dictNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [dictNumber564,pairCode_eq564] at h
  case node.node x0 x1 y0 y1 =>
    rcases h with ⟨h0,h1⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := dictListNumber_exact564 x1 y1 h1
    rw [e0,e1]
termination_by sizeOf x

private theorem dictListNumber_exact564 (xs ys : List Dictionary) (h : dictListNumber564 xs = dictListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [dictListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [dictListNumber564] at h
    | cons y ys =>
      simp only [dictListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [dictNumber_exact564 x y eq.1, dictListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 Dictionary := ⟨dictNumber564,dictNumber_exact564⟩

mutual
private def wireNumber564 : TypeWire → Nat
  | .node x0 x1 x2 => reportSlot564 0 (reportSlot564 (number564 x0) (reportSlot564 (number564 x1) (wireListNumber564 x2)))
termination_by x => sizeOf x

private def wireListNumber564 : List TypeWire → Nat
  | [] => 0
  | x::xs => (reportSlot564 (wireNumber564 x) (wireListNumber564 xs)).succ
termination_by xs => sizeOf xs
end

mutual
private theorem wireNumber_exact564 (x y : TypeWire) (h : wireNumber564 x = wireNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [wireNumber564,pairCode_eq564] at h
  case node.node x0 x1 x2 y0 y1 y2 =>
    rcases h with ⟨h0,h1,h2⟩
    have e0 : x0 = y0 := number_exact564 h0
    have e1 : x1 = y1 := number_exact564 h1
    have e2 : x2 = y2 := wireListNumber_exact564 x2 y2 h2
    rw [e0,e1,e2]
termination_by sizeOf x

private theorem wireListNumber_exact564 (xs ys : List TypeWire) (h : wireListNumber564 xs = wireListNumber564 ys) : xs = ys := by
  cases xs with
  | nil => cases ys <;> simp [wireListNumber564] at h ⊢
  | cons x xs =>
    cases ys with
    | nil => simp [wireListNumber564] at h
    | cons y ys =>
      simp only [wireListNumber564,Nat.succ.injEq] at h
      have eq := pairCode_eq564.mp h
      rw [wireNumber_exact564 x y eq.1, wireListNumber_exact564 xs ys eq.2]
termination_by sizeOf xs
end

private instance : Numeric564 TypeWire := ⟨wireNumber564,wireNumber_exact564⟩

private def equationNumber564 (x : GeneralDeclarations.Equation) : Nat :=
  number564 (x.id,x.name,x.rhs)

private theorem equationNumber_exact564 (x y : GeneralDeclarations.Equation) (h : equationNumber564 x = equationNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [GeneralDeclarations.Equation.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 GeneralDeclarations.Equation := ⟨equationNumber564,equationNumber_exact564⟩

private def outputNumber564 (x : GeneralSourceState.Output) : Nat :=
  number564 (x.name,x.target)

private theorem outputNumber_exact564 (x y : GeneralSourceState.Output) (h : outputNumber564 x = outputNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [GeneralSourceState.Output.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 GeneralSourceState.Output := ⟨outputNumber564,outputNumber_exact564⟩

private def bodyNumber564 : GeneralDictionaryAssociatedProvenance.Body → Nat
  | .explicit eq => reportSlot564 0 (number564 eq)
  | .default a b t => reportSlot564 1 (number564 (a,b,t))

private theorem bodyNumber_exact564 (x y : GeneralDictionaryAssociatedProvenance.Body)
    (h : bodyNumber564 x = bodyNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [bodyNumber564,pairCode_eq564] at h
  case explicit.explicit a b => rw [number_exact564 h]
  case default.default a b t x y s =>
    have same : (a,b,t) = (x,y,s) := number_exact564 h
    simpa only [Prod.mk.injEq, GeneralDictionaryAssociatedProvenance.Body.default.injEq] using same

private instance : Numeric564 GeneralDictionaryAssociatedProvenance.Body :=
  ⟨bodyNumber564,bodyNumber_exact564⟩

private def verdictNumber564 : CommonRoleOutermostResolver.Result → Nat
  | .pending => reportSlot564 0 0
  | .selected d => reportSlot564 1 (number564 d)
  | .ambiguous => reportSlot564 2 0
  | .rejected => reportSlot564 3 0

private theorem verdictNumber_exact564 (x y : CommonRoleOutermostResolver.Result)
    (h : verdictNumber564 x = verdictNumber564 y) : x = y := by
  cases x <;> cases y <;> simp [verdictNumber564,pairCode_eq564] at h ⊢
  exact number_exact564 h

private instance : Numeric564 CommonRoleOutermostResolver.Result :=
  ⟨verdictNumber564,verdictNumber_exact564⟩

private def writeNumber564 (x : Write) : Nat :=
  number564 (x.occurrence,x.declarationOrdinal,x.outputOrdinal,x.target,x.body,x.typedRhs)

private theorem writeNumber_exact564 (x y : Write) (h : writeNumber564 x = writeNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [Write.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 Write := ⟨writeNumber564,writeNumber_exact564⟩

private def resultNumber564 (x : Result) : Nat :=
  number564 (x.tree,x.verdict,x.writes)

private theorem resultNumber_exact564 (x y : Result) (h : resultNumber564 x = resultNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [Result.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 Result := ⟨resultNumber564,resultNumber_exact564⟩

private def keyNumber564 (x : G07Key508) : Nat :=
  number564 (x.parent,x.index,x.authoredOrdinal,x.argument,x.original,x.binder,x.captured,x.removed)

private theorem keyNumber_exact564 (x y : G07Key508) (h : keyNumber564 x = keyNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [G07Key508.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 G07Key508 := ⟨keyNumber564,keyNumber_exact564⟩

private def shapeNumber564 (x : EndpointShape508) : Nat :=
  number564 (x.rows,x.ending,x.fields)

private theorem shapeNumber_exact564 (x y : EndpointShape508) (h : shapeNumber564 x = shapeNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [EndpointShape508.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 EndpointShape508 := ⟨shapeNumber564,shapeNumber_exact564⟩

private def useNumber564 (x : G07UseKey508) : Nat :=
  number564 (x.clauseOrdinal,x.clauseId,x.argumentOrdinal,x.child,x.actualChildArgument)

private theorem useNumber_exact564 (x y : G07UseKey508) (h : useNumber564 x = useNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [G07UseKey508.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 G07UseKey508 := ⟨useNumber564,useNumber_exact564⟩

private def selectedNumber564 (x : SelectedReportKey564) : Nat :=
  number564 (x.key,x.lo,x.hi,x.useKey,x.report)

private theorem selectedNumber_exact564 (x y : SelectedReportKey564) (h : selectedNumber564 x = selectedNumber564 y) :
    x = y := by
  cases x; cases y
  have same := number_exact564 h
  simpa only [SelectedReportKey564.mk.injEq,Prod.mk.injEq] using same

private instance : Numeric564 SelectedReportKey564 := ⟨selectedNumber564,selectedNumber_exact564⟩

end ReportNumbers564

/-- The *actual* selected report tuple has a faithful natural address. Neither
capture functions nor proofs are serialized. There is no lossy digest. -/
def exactSelectedReportNumber564 (k : SelectedReportKey564) : Nat :=
  ReportNumbers564.selectedNumber564 k

theorem exact_selected_report_number_separates_every_field564 (x y : SelectedReportKey564)
    (h : exactSelectedReportNumber564 x = exactSelectedReportNumber564 y) : x = y :=
  ReportNumbers564.selectedNumber_exact564 x y h

/-- The fixed G07 source premise holds propositionally via one shared
countably indexed source. This does not implement compiler discovery. -/
theorem original_split_source_producer_holds564 : G07OriginalSplitSourceProducer517 :=
  shared_original_source_of_faithful_report_addresses564 exactSelectedReportNumber564
    exact_selected_report_number_separates_every_field564

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
