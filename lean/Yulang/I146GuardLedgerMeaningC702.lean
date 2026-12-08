import Yulang.I146GuardLedgerWalkC702
import Yulang.I146ComputedGuardPlanC701

/-! One finite Boolean ledger is interpreted by simultaneous value-only
narrowing, not by generalizing each occurrence separately. No computation
row is changed, even at recorded names. -/
namespace Yulang.I146.C702.Guard

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Build Call Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.Higher (Ext Prefix)
open Yulang.I146.C701.Joint.Computed (booleanClamp clamp_is_boolean
  good_guard_can_be_clipped_without_weakening substituteBoolean)
open Yulang.I145.C697.Clamp (upper_left)
open Yulang.Common (rowLe_refl subtype_refl)

def narrow (ss : List Nat) (ρ : Port n → Computation) : Port n → Computation
  | .site i => if ss.contains i then booleanClamp (ρ (.site i)) else ρ (.site i)
  | k => ρ k

theorem narrow_preserves_the_row (ss : List Nat) (ρ : Port n → Computation) (p : Port n) :
    (narrow ss ρ p).2 = (ρ p).2 := by
  cases p <;> try rfl
  rename_i i
  by_cases h : i ∈ ss <;> simp [narrow,h,booleanClamp]

theorem narrow_fixes_nonowners (ss : List Nat) (ρ : Port n → Computation) (p : Port n)
    (other : ∀ i ∈ ss, p ≠ .site i) :
    narrow ss ρ p = ρ p := by
  cases p <;> try rfl
  rename_i i
  have h : i ∉ ss := fun z => (other i z) rfl
  simp [narrow,h]

theorem narrow_establishes_every_obligation (ss : List Nat) (ρ : Port n → Computation)
    (i : Nat) (hit : i ∈ ss) : Common.Subtype (narrow ss ρ (.site i)).1 (.base .bool) := by
  have yes := List.contains_iff_mem.mpr hit
  simp only [narrow,yes,ite_true]
  exact clamp_is_boolean _

theorem narrow_equivalent_on_satisfying_inputs (ss : List Nat) (ρ : Port n → Computation)
    (good : ∀ i ∈ ss, Common.Subtype (ρ (.site i)).1 (.base .bool)) (k : Port n) :
    Comp.le Common.model (narrow ss ρ k) (ρ k) ∧ Comp.le Common.model (ρ k) (narrow ss ρ k) := by
  have S (d : Computation) : Comp.le Common.model d d := ⟨subtype_refl _,rowLe_refl _⟩
  cases k <;> try exact ⟨S _,S _⟩
  rename_i i
  by_cases yes : ss.contains i = true
  · rw [narrow,ite_eq_left yes]
    exact ⟨⟨upper_left _ _,rowLe_refl _⟩,
      good_guard_can_be_clipped_without_weakening _ (good i (List.contains_iff_mem.mp yes))⟩
  · simp only [narrow,yes]
    exact ⟨S _,S _⟩

theorem substitution_is_exact_on_every_name (ss : List Nat) (s : Nat)
    (ρ : Port n → Computation) :
    (fun key => (substitution ss key).eval Common.model (decode s ρ)) = decode s (narrow ss ρ) := by
  funext key
  cases key with
  | operation _ | visible _ => rfl
  | param p =>
    cases p <;> try rfl
    rename_i i
    by_cases yes : i ∈ ss <;> simp [substitution,narrow,yes,decode,booleanClamp] <;> rfl

theorem simultaneous_narrowing_interprets_any_code (ss : List Nat) (s : Nat)
    (ρ : Port n → Computation) (c : Code n) :
    (c.subst (substitution ss)).eval Common.model (decode s ρ) =
      c.eval Common.model (decode s (narrow ss ρ)) := by
  rw [CompTerm.eval_subst,substitution_is_exact_on_every_name]

theorem owns_iff_issued (b : Build n) (i : Nat) :
    ownsSite b i = true ↔ i < b.next ∧ ∃ q ∈ b.calls, q.site = i := by
  unfold ownsSite
  simp

theorem owned_sites_keep_ownership {a b : State n} (earlier : Ext a.core b.core) (i : Nat)
    (issued : ownsSite a.core.internal i = true) : ownsSite b.core.internal i = true := by
  obtain ⟨under,q,found,site⟩ := (owns_iff_issued _ _).mp issued
  obtain ⟨tail,saved⟩ := earlier.calls
  exact (owns_iff_issued _ _).mpr ⟨Nat.lt_of_lt_of_le under earlier.next,q,
    saved ▸ List.mem_append_left tail found,site⟩

theorem record_keeps_the_actual_core {g : Code n} {a b : State n}
    (step : recordGuard g a = some b) : b.core = a.core := by
  unfold recordGuard at step
  split at step
  · cases step; rfl
  · split at step
    · split at step
      · cases step; rfl
      · cases step
    · cases step

theorem record_preserves_existing_conditions {g : Code n} {a b : State n}
    (step : recordGuard g a = some b) : Prefix a.booleanSites b.booleanSites := by
  unfold recordGuard at step
  split at step
  · cases step
    exact Yulang.I146.C699.Local.Higher.prefix_refl _
  · split at step
    · split at step
      · cases step; exact ⟨[_],rfl⟩
      · cases step
    · cases step

theorem only_branch_result_owners_can_extend_the_ledger {g : Code n} {a b : State n}
    (step : recordGuard g a = some b) :
    b.booleanSites = a.booleanSites ∨
      ∃ i, g.ty = .var (.param (.site i)) ∧ ownsSite a.core.internal i = true ∧
        b.booleanSites = a.booleanSites ++ [i] := by
  unfold recordGuard at step
  split at step
  · cases step; exact .inl rfl
  · split at step
    · rename_i _ i shape
      split at step
      · rename_i owned
        cases step
        exact .inr ⟨i,shape,owned,rfl⟩
      · cases step
    · cases step

theorem one_owner_equals_the_verified_c701_plan :
    @substitution n [0] = substituteBoolean := by
  funext k
  cases k with
  | operation j | visible j => simp [substitution,substituteBoolean]
  | param p =>
    cases p with
    | argument | center _ | tail => simp [substitution,substituteBoolean]
    | site j =>
      cases j with
      | zero => rfl
      | succ j => simp [substitution,substituteBoolean]

end Yulang.I146.C702.Guard
