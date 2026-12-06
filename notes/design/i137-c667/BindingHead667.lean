import SourceAgreement667

namespace Dots.I137.C667.Mask
open Dots.I137.C666

def myHead : List UInt8 → Bool
  | 109::121::separator::_ => horizontalByte separator
  | _ => false

def terminalMy (raw : List UInt8) : Bool :=
  match TerminalWindow.parts raw with
  | some (_,line) => myHead line
  | none => false

theorem my_head_exact (line : List UInt8) : myHead line = true ↔
    ∃ sep tail, line = 109::121::sep::tail ∧ (sep = 32 ∨ sep = 9) := by
  constructor
  · intro h
    unfold myHead at h
    split at h
    · rename_i a sep rest
      exact ⟨sep,rest,rfl,by simpa [horizontalByte,Bool.or_eq_true] using h⟩
    · contradiction
  · rintro ⟨sep,tail,rfl,hs⟩
    rcases hs with h|h <;> subst sep <;> rfl

theorem terminal_my_exact (raw : List UInt8) : terminalMy raw = true ↔
    ∃ pre sep tail, TerminalWindow.Shape raw pre (109::121::sep::tail) ∧
     (sep = 32 ∨ sep = 9) := by
  constructor
  · intro h
    unfold terminalMy at h
    cases e : TerminalWindow.parts raw with
    | none => simp [e] at h
    | some p =>
      obtain ⟨pre,line⟩ := p
      rw [e] at h
      obtain ⟨sep,tail,eq,gap⟩ := (my_head_exact _).mp h
      subst line
      exact ⟨pre,sep,tail,(TerminalWindow.split_written_fixture _ _ _).mp e,gap⟩
  · rintro ⟨pre,sep,tail,shape,gap⟩
    have p := (TerminalWindow.split_written_fixture _ _ _).mpr shape
    have h := (my_head_exact _).mpr ⟨sep,tail,rfl,gap⟩
    simp [terminalMy,p,h]

/-- The observer's raw marker requirement is a separate check. In this
fixture envelope require ASCII my plus horizontal separator at the first
byte of the actual terminal line. This is not tokenization of identifiers
or an independent proof of BindingStatement. -/
def bindingPlan (raw : List UInt8) : Option PhysicalPlan :=
  if terminalMy raw then autoPlan raw else none

def bindingAgreement (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) : Option PhysicalPlan :=
  if terminalMy raw then verifySource path raw snap else none

theorem binding_plan_exact (raw : List UInt8) (p : PhysicalPlan) :
    bindingPlan raw = some p ↔
    (∃ pre sep tail, TerminalWindow.Shape raw pre (109::121::sep::tail) ∧
      (sep = 32 ∨ sep = 9)) ∧ PlanWritten raw p := by
  rw [← terminal_my_exact]
  by_cases h : terminalMy raw = true <;> simp [bindingPlan,h,auto_plan_exact]

theorem binding_agreement_exact (path : String) (raw : List UInt8)
    (snap : OriginalWindowGuard.Observation) (p : PhysicalPlan) :
    bindingAgreement path raw snap = some p ↔ terminalMy raw = true ∧
      SourceWritten path raw snap p := by
  by_cases h : terminalMy raw = true <;>
    simp [bindingAgreement,h,verify_source_exact]

#print axioms my_head_exact
#print axioms terminal_my_exact
#print axioms binding_plan_exact
#print axioms binding_agreement_exact

end Dots.I137.C667.Mask
