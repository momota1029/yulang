import Yulang.I144DeferralConservationC695

namespace Yulang.I144.C695.CoverageCriterion
open C690.Fragment (Program)
open C690.Interface (Typed Valuation Residual)
open Yulang.I142.C677 (Input)

def Listed {i : Program s n} (view : View i) : Prop :=
  ∀ v out, Typed i v out ↔ ∃ a ∈ view.plans, a.Up v out

def Principal {i : Program s n} (view : View i) : Prop :=
  (∃ v out, Typed i v out) → ∃ a ∈ view.plans, ∀ v out, Typed i v out ↔ a.Up v out

def PendingEmpty {i : Program s n} (view : View i) : Prop :=
  ∀ r, view.remaining = some r → ∀ v out, ¬ Typed i v out

def PriorReturnedExact (i : Input s) (n : Nat) : Prop :=
  ∀ xs, legacy (Program.ground (n := n) i) = .returned xs →
    Listed (View.kept (.returned xs))

def PriorReturnedPrincipal (i : Input s) (n : Nat) : Prop :=
  ∀ xs, legacy (Program.ground (n := n) i) = .returned xs →
    Principal (View.kept (.returned xs))

theorem has_residual_no_scheme {i : Program s n} (view : View i) (r : Residual i)
    (h : view.remaining = some r) : view.plans = [] := by
  cases view with
  | kept old => cases old <;> simp_all [View.remaining,View.plans,C690.Interface.Outcome.results]
  | certificate no => contradiction
  | resumed pr => contradiction

theorem listed_pending_empty {i : Program s n} (w : View i) (law : Listed w) : PendingEmpty w := by
  intro r found v out typed
  obtain ⟨a,m,_⟩ := (law v out).mp typed
  rw [has_residual_no_scheme w r found] at m
  exact List.not_mem_nil m

theorem principal_pending_empty {i : Program s n} (w : View i) (law : Principal w) : PendingEmpty w := by
  intro r found v out typed
  obtain ⟨a,m,_⟩ := law ⟨v,out,typed⟩
  rw [has_residual_no_scheme w r found] at m
  exact List.not_mem_nil m

theorem ground_listed_iff (i : Input s) :
    Listed (run (Program.ground (n := n) i)) ↔
      PriorReturnedExact i n ∧ PendingEmpty (run (Program.ground (n := n) i)) := by
  constructor
  · exact fun h => ⟨fun xs old => by simpa [run,old,ground] using h,
        listed_pending_empty _ h⟩
  · rintro ⟨returned,pending⟩ v out
    constructor
    · intro typed
      cases old : legacy (Program.ground (n := n) i) with
      | returned xs =>
        simpa [run,old,ground] using (returned xs old v out).mp typed
      | rejected no => exact (no v out typed).elim
      | deferred r =>
        have model := (Conservation.joined_exact_conservation (.ground i) r old v out).mp typed
        rcases model with known | ⟨h,_⟩
        · exact known
        · exact (pending r h v out typed).elim
    · rintro ⟨p,_,h⟩
      exact view_sound _ p v out h

theorem resumed_only_after_ground_deferral (i : Input s) (r : Residual (Program.ground (n := n) i)) :
    (∃ p, ground i (.deferred r) = .resumed p) ∨
      (ground i (.deferred r)).rejects = true ∨ (ground i (.deferred r)).remaining = some r := by
  by_cases banned : (C690.Fragment.test (Program.ground (n := n) i) &&
      Yulang.I143.C687.LiteralCallReject.check i) = true
  · exact Or.inr (Or.inl (by simp [ground,banned,View.rejects]))
  · cases found : C694.ArrowPilot.prepare i with
    | none => exact Or.inr (Or.inr (by simp [ground,banned,found,View.remaining]))
    | some p => exact Or.inl ⟨makeReceipt i r p,by simp [ground,banned,found]⟩

theorem ground_principal_iff (i : Input s) :
    Principal (run (Program.ground (n := n) i)) ↔
      PriorReturnedPrincipal i n ∧ PendingEmpty (run (Program.ground (n := n) i)) := by
  constructor
  · exact fun h => ⟨fun xs old => by simpa [run,old,ground] using h,
        principal_pending_empty _ h⟩
  · rintro ⟨returned,pending⟩ ⟨v,out,typed⟩
    cases old : legacy (Program.ground (n := n) i) with
    | returned xs =>
      simpa [run,old,ground] using returned xs old ⟨v,out,typed⟩
    | rejected no => exact (no v out typed).elim
    | deferred r =>
      have obs : run (Program.ground (n := n) i) = ground i (.deferred r) := by simp [run,old]
      rcases resumed_only_after_ground_deferral i r with ⟨p,found⟩ | no | keep
      · rw [obs,found]
        exact ⟨p.plan,List.mem_singleton_self _,fun vv oo =>
          (C690.Rejection.deferred_models p.before vv oo).symm.trans (p.models vv oo)⟩
      · exact (C695.refusal_sound _ (obs.symm ▸ no) v out typed).elim
      · exact (pending r (obs.symm ▸ keep) v out typed).elim

theorem all_listed_in_F_iff :
    (∀ {s n} (i : Program s n), C690.Interface.Admissible i →
      C690.Fragment.F i → Listed (FamilyHandoff.Joined i)) ↔
    (∀ {s n} (g : Input s), C690.Interface.Admissible (Program.ground (n := n) g) →
      C690.Fragment.F (Program.ground (n := n) g) →
      PriorReturnedExact g n ∧ PendingEmpty (run (Program.ground (n := n) g))) := by
  constructor
  · intro every s n g ad f
    exact (ground_listed_iff g).mp (every (.ground g) ad f)
  · intro groundChecks s n i ad f
    cases i with
    | ground g => exact (ground_listed_iff g).mpr (groundChecks g ad f)
    | family z => exact FamilyHandoff.joined_family_exact z f

theorem all_principal_in_F_iff :
    (∀ {s n} (i : Program s n), C690.Interface.Admissible i →
      C690.Fragment.F i → Principal (FamilyHandoff.Joined i)) ↔
    (∀ {s n} (g : Input s), C690.Interface.Admissible (Program.ground (n := n) g) →
      C690.Fragment.F (Program.ground (n := n) g) →
      PriorReturnedPrincipal g n ∧ PendingEmpty (run (Program.ground (n := n) g))) := by
  constructor
  · intro every s n g ad f
    exact (ground_principal_iff g).mp (every (.ground g) ad f)
  · intro groundChecks s n i ad f
    cases i with
    | ground g => exact (ground_principal_iff g).mpr (groundChecks g ad f)
    | family z => exact fun _ => FamilyHandoff.joined_family_principal z f

end Yulang.I144.C695.CoverageCriterion
