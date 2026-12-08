import Yulang.I144FamilyHandoffContractC695
import Yulang.I144ActualResumeProofC695

namespace Yulang.I144.C695.FamilyHandoff
open C690.Fragment (Program F test)
open C690.Interface (Outcome Residual Typed Admissible)
open C693.GenericFamily
open Yulang.I143.C689

theorem actual_first (i : SymbolicEntry.Input n) :
    start (s := s) i = .deferred (.family i) := rfl

theorem returned_unchanged (i : SymbolicEntry.Input n)
    (p : List (C690.Interface.Scheme (Program.family (s := s) i))) :
    resume i (.returned p) = .kept (.returned p) := rfl

theorem refusal_unchanged (i : SymbolicEntry.Input n)
    (no : ∀ v out, ¬ Typed (Program.family (s := s) i) v out) :
    resume i (.rejected no) = .kept (.rejected no) := rfl

theorem resume_authentic (i : SymbolicEntry.Input n) (old : Outcome (Program.family (s := s) i))
    (r : Receipt (Program.family (s := s) i)) (h : resume i old = .resumed r) :
    old = .deferred r.before := by
  cases old with
  | returned p => rw [returned_unchanged] at h; contradiction
  | rejected no => rw [refusal_unchanged] at h; contradiction
  | deferred back =>
    by_cases ok : test (Program.family (s := s) i) = true
    · cases p : compile ([] : List (Slot (fromFamily i.table) 1 Unit)) i.ast with
      | none => simp [resume,ok,p] at h
      | some root =>
        have same : receipt i back root = r := View.resumed.inj (by simpa [resume,ok,p] using h)
        cases same
        rfl
    · simp [resume,ok] at h

theorem authentic_models (i : SymbolicEntry.Input n)
    (r : Receipt (Program.family (s := s) i)) (h : FamilyHandoff.run i = .resumed r) :
    start i = .deferred r.before ∧ ∀ v out, r.before.Holds v out ↔ r.plan.Up v out :=
  ⟨resume_authentic i _ r h,r.models⟩

theorem family_compiles (i : SymbolicEntry.Input n) (ok : F (Program.family (s := s) i)) :
    ∃ p : Root i, compile ([] : List (Slot (fromFamily i.table) 1 Unit)) i.ast = some p := by
  change test (Program.family (s := s) i) = true at ok
  have eligible : C690.Fragment.expr i.table.length [] false i.ast = true :=
    (Bool.and_eq_true_iff.mp ok).1
  exact covers i.ast ([] : List (Slot (fromFamily i.table) 1 Unit)) [] false rfl
    (by rw [from_family_length]; exact eligible)
    (zeroHandlers_of_table (fromFamily i.table) i.ast (from_family_locals i.table))

theorem fixed_family : FixedFamily := by
  intro s n i eligible
  obtain ⟨p,found⟩ := family_compiles i eligible
  have ok : test (Program.family (s := s) i) = true := eligible
  refine ⟨receipt i (.family i) p,?_ ,rfl,plan_exact i p⟩
  simp [FamilyHandoff.run,actual_first,resume,ok,found]

theorem out_of_f_keeps (i : SymbolicEntry.Input n) (off : test (Program.family (s := s) i) = false) :
    FamilyHandoff.run (s := s) i = .kept (.deferred (.family i)) := by
  simp [FamilyHandoff.run,actual_first,resume,off]

theorem resume_safe (i : SymbolicEntry.Input n) (legacyValue : Outcome (Program.family (s := s) i))
    (bad : (resume i legacyValue).rejects = true) :
    ∀ v out, ¬ Typed (Program.family (s := s) i) v out := by
  let i' := Program.family (s := s) i
  cases h : resume i legacyValue with
  | kept v =>
    rw [h] at bad
    exact C690.Rejection.outcome_refutation v bad
  | certificate no => exact no
  | resumed p => rw [h] at bad; contradiction

theorem joined_safe : FixedJoinedRejection := by
  intro s n i bad
  cases i with
  | ground i => exact C695.refusal_sound (.ground i) bad
  | family i => exact resume_safe i (start i) bad

theorem joined_family_exact (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i)) (v out) :
    Typed (Program.family (s := s) i) v out ↔
      ∃ p ∈ (Joined (Program.family (s := s) i)).plans, p.Up v out := by
  obtain ⟨r,h,_,ex⟩ := fixed_family i inside
  change _ ↔ ∃ p ∈ (FamilyHandoff.run (s := s) i).plans, _
  rw [h]
  simpa only [View.plans,List.mem_singleton,exists_eq_left] using ex v out

theorem joined_family_principal (i : SymbolicEntry.Input n) (inside : F (Program.family (s := s) i)) :
    ∃ p ∈ (Joined (Program.family (s := s) i)).plans,
      ∀ v out, Typed (Program.family (s := s) i) v out ↔ p.Up v out := by
  obtain ⟨r,found,_,h⟩ := fixed_family i inside
  change ∃ p ∈ (FamilyHandoff.run (s := s) i).plans, _
  rw [found]
  exact ⟨r.plan,List.mem_singleton_self _,h⟩

theorem joined_ground_exact (i : Yulang.I142.C677.Input s) (r : Residual (Program.ground (n := n) i))
    (ad : Admissible (Program.ground (n := n) i)) (inside : F (Program.ground (n := n) i))
    (actual : legacy (.ground i) = .deferred r) (supported : C694.ArrowPilot.supported i = true) (v out) :
    Typed (Program.ground (n := n) i) v out ↔
      ∃ p ∈ (Joined (Program.ground (n := n) i)).plans, p.Up v out :=
  C695.fixed_exact i r ad inside actual supported v out

end Yulang.I144.C695.FamilyHandoff
