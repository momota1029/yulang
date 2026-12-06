import AutomaticMasks667

namespace Dots.I137.C667.Mask
open Dots.I137.C666

def scopedCandidates (raw needle : List UInt8) (w : Range) (zones : List Range) : List Nat :=
  (clearCandidates raw needle zones).filter (fun k => decide (w.lo ≤ k ∧ k+needle.length ≤ w.hi))

theorem scoped_candidates_exact (raw needle : List UInt8) (w : Range) (zones : List Range)
    (i : Nat) : i ∈ scopedCandidates raw needle w zones ↔
      occursAt raw needle i ∧ (∀ z ∈ zones, disjoint z (candidateRange needle i)) ∧
      w.lo ≤ i ∧ i+needle.length ≤ w.hi := by
  simp [scopedCandidates,clear_candidates_exact,and_assoc]

def onlyNat : List Nat → Option Nat
  | [i] => some i
  | _ => none

theorem only_nat_iff (l : List Nat) (i : Nat) : onlyNat l = some i ↔ l=[i] := by
  cases l with
  | nil => simp [onlyNat]
  | cons x xs =>
    cases xs <;> simp [onlyNat]

structure PhysicalPlan where
  window : Range
  zones : List Range
  opener : Nat
  mark : Nat
  spans : Three
  deriving DecidableEq, Repr

/-- A conservative byte fixture oracle. No supplied lexical mask, receiver
position, field marker or terminal window is trusted. The ASCII marker
needles themselves are deliberately fixed for this tiny envelope. -/
def autoPlan (raw : List UInt8) : Option PhysicalPlan := do
  let (lo,hi) ← TerminalWindow.window raw
  let w := Range.mk lo hi
  let zones ← automaticMasks raw
  let e ← onlyNat (scopedCandidates raw [61,32,40] w zones)
  let o := e+2
  let m ← onlyNat (scopedCandidates raw [41,46] w zones)
  let t ← guardedAt raw w o m zones
  return ⟨w,zones,o,m,t⟩

def PlanWritten (raw : List UInt8) (p : PhysicalPlan) : Prop :=
  TerminalWindow.window raw = some (p.window.lo,p.window.hi) ∧
    AutoWritten raw p.zones ∧ ∃ eqPos,
    scopedCandidates raw [61,32,40] p.window p.zones = [eqPos] ∧ p.opener = eqPos+2 ∧
    scopedCandidates raw [41,46] p.window p.zones = [p.mark] ∧
    guardedAt raw p.window p.opener p.mark p.zones = some p.spans

theorem auto_plan_exact (raw : List UInt8) (p : PhysicalPlan) :
    autoPlan raw = some p ↔ PlanWritten raw p := by
  constructor
  · intro h
    unfold autoPlan at h
    cases w : TerminalWindow.window raw with
    | none => simp [w] at h
    | some pair =>
      obtain ⟨lo,hi⟩ := pair
      cases z : automaticMasks raw with
      | none => simp [w,z] at h
      | some zones =>
        cases e : onlyNat (scopedCandidates raw [61,32,40] ⟨lo,hi⟩ zones) with
        | none => simp [w,z,e] at h
        | some eqPos =>
          cases m : onlyNat (scopedCandidates raw [41,46] ⟨lo,hi⟩ zones) with
          | none => simp [w,z,e,m] at h
          | some mark =>
            cases a : guardedAt raw ⟨lo,hi⟩ (eqPos+2) mark zones with
            | none => simp [w,z,e,m,a] at h
            | some t =>
              have same : PhysicalPlan.mk ⟨lo,hi⟩ zones (eqPos+2) mark t = p := by
                simpa [w,z,e,m,a] using h
              subst p
              exact ⟨w,(automatic_masks_exact _ _).mp z,eqPos,
                (only_nat_iff _ _).mp e,rfl,(only_nat_iff _ _).mp m,a⟩
  · rintro ⟨win,z,pos,b,ep,dm,out⟩
    have z' := (automatic_masks_exact _ _).mpr z
    have b' := (only_nat_iff _ _).mpr b
    have dm' := (only_nat_iff _ _).mpr dm
    cases ws : p.window with
    | mk i j =>
      have w' : TerminalWindow.window raw = some (i,j) := by simpa [ws] using win
      rw [ws,ep] at out
      rw [ws] at b' dm'
      simp [autoPlan,w',z',b',dm',out] 
      cases p
      simp_all

theorem auto_plan_uses_actual_coordinates (raw : List UInt8) (p : PhysicalPlan)
    (ok : autoPlan raw = some p) :
    IntendedWindow p.window p.spans ∧
    occursAt raw [41,46] p.mark ∧
    ∀ z ∈ p.zones, disjoint z (candidateRange [41,46] p.mark) := by
  obtain ⟨_,_,_,_,_,_,rule⟩ := (auto_plan_exact _ _).mp ok
  have positive := guarded_reports_only_clear_delimiter _ _ _ _ _ _ rule
  exact ⟨guarded_preserves_physical_order _ _ _ _ _ _ rule,
    (clear_candidates_exact _ _ _ _).mp positive⟩

theorem no_automatic_masks_no_physical_plan (raw : List UInt8)
    (h : automaticMasks raw = none) : autoPlan raw = none := by
  cases w : TerminalWindow.window raw <;> simp [autoPlan,w,h]

#print axioms scoped_candidates_exact
#print axioms only_nat_iff
#print axioms auto_plan_exact
#print axioms auto_plan_uses_actual_coordinates
#print axioms no_automatic_masks_no_physical_plan

end Dots.I137.C667.Mask
