import Yulang.I144FamilyHandoffProofC695

/-! Conservation is not full coverage by returned schemes. The second
disjunct explicitly retains the original unsolved residual. -/
namespace Yulang.I144.C695.Conservation
open C690.Fragment (Program)
open C690.Interface (Outcome Residual Typed Valuation)
open Yulang.I142.C677 (Input)

def initial : (i : Program s n) → Outcome i
  | .ground i => legacy (.ground i)
  | .family i => FamilyHandoff.start i

def Carried {i : Program s n} (before : Residual i) (after : View i)
    (v : Valuation i) (out : CommonEffectRequestGeneration.Computation) : Prop :=
  (∃ a ∈ after.plans, a.Up v out) ∨ (after.remaining = some before ∧ before.Holds v out)

theorem kept_conserves {i : Program s n} (r : Residual i) (v) (out) :
    Typed i v out ↔ Carried r (.kept (.deferred r)) v out := by
  change _ ↔ (∃ a ∈ ([] : List (C691.Scheme i)), a.Up v out) ∨
    (some r = some r ∧ r.Holds v out)
  simpa using (C690.Rejection.deferred_models r v out).symm

theorem resumed_conserves {i : Program s n} (r : Receipt i) (v) (out) :
    Typed i v out ↔ Carried r.before (.resumed r) v out := by
  change _ ↔ (∃ a ∈ [r.plan], a.Up v out) ∨ (none = some r.before ∧ r.before.Holds v out)
  have exactness : Typed i v out ↔ r.plan.Up v out :=
    (C690.Rejection.deferred_models r.before v out).symm.trans (r.models v out)
  simpa using exactness

theorem certificate_conserves {i : Program s n} (r : Residual i) (v) (out)
    (no : ∀ v out, ¬ Typed i v out) :
    Typed i v out ↔ Carried r (.certificate no) v out := by
  change _ ↔ (∃ a ∈ ([] : List (C691.Scheme i)), a.Up v out) ∨
    (none = some r ∧ r.Holds v out)
  simp [no]

theorem ground_from_deferred (i : Input s) (r : Residual (Program.ground (n := n) i)) (v out) :
    Typed (Program.ground (n := n) i) v out ↔ Carried r (ground i (.deferred r)) v out := by
  by_cases banned : (C690.Fragment.test (Program.ground (n := n) i) &&
      Yulang.I143.C687.LiteralCallReject.check i) = true
  · simp only [ground,banned,↓reduceDIte]
    apply certificate_conserves
  · cases found : C694.ArrowPilot.prepare i with
    | none => simpa [ground,banned,found] using kept_conserves r v out
    | some p =>
      have h := resumed_conserves (makeReceipt i r p) v out
      change _ ↔ Carried r (.resumed (makeReceipt i r p)) v out at h
      simpa [ground,banned,found] using h

theorem family_from_deferred (i : Yulang.I143.C689.SymbolicEntry.Input n)
    (r : Residual (Program.family (s := s) i)) (v out) :
    Typed (Program.family (s := s) i) v out ↔
      Carried r (FamilyHandoff.resume i (.deferred r)) v out := by
  by_cases ok : C690.Fragment.test (Program.family (s := s) i) = true
  · cases found : C693.GenericFamily.compile
      ([] : List (C693.GenericFamily.Slot (C693.GenericFamily.fromFamily i.table) 1 Unit)) i.ast with
    | none => simpa only [FamilyHandoff.resume,ok,ite_true,found] using kept_conserves r v out
    | some p =>
      have h := resumed_conserves (FamilyHandoff.receipt i r p) v out
      change _ ↔ Carried r (.resumed (FamilyHandoff.receipt i r p)) v out at h
      simpa [FamilyHandoff.resume,ok,found] using h
  · simpa [FamilyHandoff.resume,ok] using kept_conserves r v out

theorem joined_exact_conservation (i : Program s n) (r : Residual i)
    (atStart : initial i = .deferred r) (v out) :
    Typed i v out ↔ Carried r (FamilyHandoff.Joined i) v out := by
  cases i with
  | ground i =>
    change legacy (.ground i) = .deferred r at atStart
    change _ ↔ Carried r (ground i (legacy (.ground i))) v out
    rw [atStart]
    exact ground_from_deferred i r v out
  | family i =>
    change FamilyHandoff.start i = .deferred r at atStart
    change _ ↔ Carried r (FamilyHandoff.resume i (FamilyHandoff.start i)) v out
    rw [atStart]
    exact family_from_deferred i r v out

theorem no_remaining_is_exact (i : Program s n) (r : Residual i)
    (atStart : initial i = .deferred r) (complete : (FamilyHandoff.Joined i).remaining = none) (v out) :
    Typed i v out ↔ ∃ a ∈ (FamilyHandoff.Joined i).plans, a.Up v out := by
  simpa [Carried,complete] using joined_exact_conservation i r atStart v out

theorem remaining_is_the_original (i : Program s n) (r r' : Residual i)
    (atStart : initial i = .deferred r) (left : (FamilyHandoff.Joined i).remaining = some r') :
    r' = r := by
  cases i with
  | ground i =>
    change legacy (.ground i) = .deferred r at atStart
    change (ground i (legacy (.ground i))).remaining = some r' at left
    rw [atStart] at left
    by_cases banned : (C690.Fragment.test (Program.ground (n := n) i) &&
        Yulang.I143.C687.LiteralCallReject.check i) = true
    · simp [ground,banned,View.remaining] at left
    · cases found : C694.ArrowPilot.prepare i with
      | none => simpa [ground,banned,found,View.remaining] using left.symm
      | some p => simp [ground,banned,found,View.remaining] at left
  | family i =>
    change FamilyHandoff.start i = .deferred r at atStart
    change (FamilyHandoff.resume i (FamilyHandoff.start i)).remaining = some r' at left
    rw [atStart] at left
    by_cases ok : C690.Fragment.test (Program.family (s := s) i) = true
    · cases found : C693.GenericFamily.compile
        ([] : List (C693.GenericFamily.Slot (C693.GenericFamily.fromFamily i.table) 1 Unit)) i.ast with
      | none => simpa [FamilyHandoff.resume,ok,found,View.remaining] using left.symm
      | some p => simp [FamilyHandoff.resume,ok,found,View.remaining] at left
    · simpa [FamilyHandoff.resume,ok,View.remaining] using left.symm

end Yulang.I144.C695.Conservation
