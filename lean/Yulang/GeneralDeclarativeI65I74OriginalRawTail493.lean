import Yulang.GeneralDeclarativeI65I74OpenTailEntry414

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open Checker408 (Problem)
open List410 (ExactEscapeWire checkExactEscape exact_escape_refutes_raw_root_K2410)

/-- Original raw names for the particular record decomposition named
by the report; these do not create new raw locations. -/
structure RawTailNames493 where
  root : Nat
  label : Nat
  field : Nat
  tail : Nat
  deriving DecidableEq

def OriginalRawTailFragment493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Prop :=
  p.root.demand.arguments = [point a.root] ∧ p.root.demand.outputs = [] ∧
  a.root ≠ a.field ∧ a.root ≠ a.tail ∧ a.field ≠ a.tail ∧
  (∃ o : Origin, p.state.core.origins[w.original]? = some o ∧
    o.slot = a.root ∧ o.endpoint = openTerm a.label a.field a.tail) ∧
  openRow a.root a.label a.field a.tail ∈ p.state.core.current.ordinary.equations ∧
  intRow a.field ∈ p.state.core.current.ordinary.equations ∧
  (∀ e ∈ p.state.core.current.ordinary.equations, e.left ≠ a.tail) ∧
  (∀ o ∈ p.state.core.origins, o.slot ≠ a.tail)

def originalTailEndpointMatches493 (o : Origin) (a : RawTailNames493) : Bool :=
  match o.endpoint with
  | .ordinary (.record label (.var field) (.var tail)) =>
    decide (o.slot = a.root ∧ label = a.label ∧ field = a.field ∧ tail = a.tail)
  | _ => false

private theorem originalTailEndpointMatches493_exact (o : Origin) (a : RawTailNames493) :
    originalTailEndpointMatches493 o a = true ↔
      o.slot = a.root ∧ o.endpoint = openTerm a.label a.field a.tail := by
  unfold originalTailEndpointMatches493
  split
  · simp_all [openTerm]
  · rename_i other h
    apply iff_of_false (by decide)
    intro eq
    exact h a.label a.field a.tail eq.2

def checkOriginalTailOrigin493 (p : Problem) (index : Nat) (a : RawTailNames493) : Bool :=
  match p.state.core.origins[index]? with
  | none => false
  | some o => originalTailEndpointMatches493 o a

theorem checkOriginalTailOrigin493_exact (p : Problem) (idx : Nat) (a : RawTailNames493) :
    checkOriginalTailOrigin493 p idx a = true ↔
      ∃ o : Origin, p.state.core.origins[idx]? = some o ∧
        o.slot = a.root ∧ o.endpoint = openTerm a.label a.field a.tail := by
  unfold checkOriginalTailOrigin493
  cases found : p.state.core.origins[idx]? <;> simp [originalTailEndpointMatches493_exact]

def originalTailCapture493 (p : Problem) (root : Nat) : Bool :=
  match p.root.demand.arguments with
  | [arg] => decide (arg.lower = root ∧ arg.center = root ∧ arg.upper = root)
  | _ => false

private theorem originalTailCapture493_exact (p : Problem) (root : Nat) :
    originalTailCapture493 p root = true ↔ p.root.demand.arguments = [point root] := by
  unfold originalTailCapture493
  cases seen : p.root.demand.arguments with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => cases a <;> simp [point, and_comm]
    | cons b rest => simp

/-- Checks the requested fragment against the original finite graph.
Lack of a direct raw equation is not language-level lack of information. -/
def checkOriginalRawTailFragment493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Bool :=
  let s := p.state.core.current.ordinary
  (originalTailCapture493 p a.root && (p.root.demand.outputs.isEmpty &&
   (decide (a.root ≠ a.field ∧ a.root ≠ a.tail ∧ a.field ≠ a.tail) &&
   (checkOriginalTailOrigin493 p w.original a &&
    (decide (openRow a.root a.label a.field a.tail ∈ s.equations) &&
     (decide (intRow a.field ∈ s.equations) &&
      (s.equations.all (fun e => decide (e.left ≠ a.tail)) &&
       p.state.core.origins.all (fun o => decide (o.slot ≠ a.tail)))))))))

theorem checkOriginalRawTailFragment493_exact (p : Problem) (w : OpenWire) (a : RawTailNames493) :
    checkOriginalRawTailFragment493 p w a = true ↔ OriginalRawTailFragment493 p w a := by
  simp only [checkOriginalRawTailFragment493,OriginalRawTailFragment493,Bool.and_eq_true,
    decide_eq_true_eq,checkOriginalTailOrigin493_exact,List.all_eq_true,
    originalTailCapture493_exact,List.isEmpty_iff, and_assoc]

def checkOriginalRawUnboundTail493 (p : Problem) (w : OpenWire) (a : RawTailNames493) : Bool :=
  checkOriginalRawTailFragment493 p w a &&
    checkExactEscape p.state.core.current.ordinary a.root w.rootEscape

theorem checkOriginalRawUnboundTail493_exact (p : Problem) (w : OpenWire) (a : RawTailNames493) :
    checkOriginalRawUnboundTail493 p w a = true ↔
      OriginalRawTailFragment493 p w a ∧
      checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true := by
  simp only [checkOriginalRawUnboundTail493, Bool.and_eq_true,checkOriginalRawTailFragment493_exact]

theorem checkedOriginalRawUnboundTail493_excludes_original_root_K2 {p : Problem} {w : OpenWire}
    {a : RawTailNames493} (checked : checkOriginalRawUnboundTail493 p w a = true) :
    OriginalRawTailFragment493 p w a ∧ ¬ RootCycle p.state p.root := by
  obtain ⟨actual,escape⟩ := (checkOriginalRawUnboundTail493_exact p w a).mp checked
  refine ⟨actual,?_⟩
  rintro ⟨argument,inDemand,cycle⟩
  rw [actual.1] at inDemand
  cases List.mem_singleton.mp inDemand
  exact exact_escape_refutes_raw_root_K2410 escape cycle

theorem existingOpenTail414_supplies_original_raw_fragment493 (p : Problem)
    (a : OpenInput p.state p.root) (w : OpenWire) (original : p.state.core.origins[w.original]? = some a.origin)
    (escape : checkExactEscape p.state.core.current.ordinary a.root w.rootEscape = true) :
    checkOriginalRawUnboundTail493 p w ⟨a.root,a.label,a.field,a.tail⟩ = true := by
  apply (checkOriginalRawUnboundTail493_exact _ _ _).mpr
  refine ⟨⟨a.args,a.noOutputs,a.rootField,a.rootTail,a.fieldTail,⟨a.origin,original,a.originSlot,a.literal⟩,
    ?_,?_,no_row_for_actual_tail414 a,a.noTailOrigin⟩,escape⟩
  · rw [a.exactRows]
    simp
  · rw [a.exactRows]
    simp

theorem originalRawUnboundTail493_rejects_direct_tail_row {p : Problem} {w : OpenWire}
    {a : RawTailNames493} {e : Equation} (atTail : e.left = a.tail)
    (actual : e ∈ p.state.core.current.ordinary.equations) :
    checkOriginalRawUnboundTail493 p w a = false := by
  cases ran : checkOriginalRawUnboundTail493 p w a
  · rfl
  · have exact := (checkOriginalRawUnboundTail493_exact p w a).mp ran
    exact False.elim (exact.1.2.2.2.2.2.2.2.2.1 e actual atTail)

theorem originalRawUnboundTail493_rejects_root_K2 {p : Problem} {w : OpenWire}
    {a : RawTailNames493} (recursive : RootCycle p.state p.root) :
    checkOriginalRawUnboundTail493 p w a = false := by
  cases ran : checkOriginalRawUnboundTail493 p w a
  · rfl
  · exact False.elim ((checkedOriginalRawUnboundTail493_excludes_original_root_K2 ran).2 recursive)

theorem originalRawTailNames493_unique_for_same_wire {p : Problem} {w : OpenWire}
    {a b : RawTailNames493} (left : OriginalRawTailFragment493 p w a)
    (right : OriginalRawTailFragment493 p w b) : a = b := by
  obtain ⟨o,l,lo,le⟩ := left.2.2.2.2.2.1
  obtain ⟨o',r,ro,re⟩ := right.2.2.2.2.2.1
  have same := Option.some.inj (l.symm.trans r)
  subst o'
  have root := lo.symm.trans ro
  have components := le.symm.trans re
  cases a
  cases b
  simpa [openTerm, and_assoc] using And.intro root components

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
