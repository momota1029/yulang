import Yulang.I146GuardLedgerScopeC702

/-! Structural Boolean checks on the generated value, not on the input
AST's shape. Union contributes all its own operands' obligations;
unsupported constructors do not produce a checked result. -/
namespace Yulang.I146.C702.Guard.Compound

open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Build Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.Higher (ext_refl)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.CommonEffectTypeNormalisation (bottom_subtype)

def collect (b : Build n) : TyTerm (Name (Port n)) → Option (List Nat)
  | .base .bool | .bottom => some []
  | .var (.param (.site i)) => if ownsSite b i then some [i] else none
  | .union l r => do return (← collect b l) ++ (← collect b r)
  | _ => none

theorem recorded_names_have_actual_owners (b : Build n) (t : TyTerm (Name (Port n))) :
    ∀ q, collect b t = some q → ∀ i ∈ q, ownsSite b i = true := by
  induction t with
  | var k =>
    cases k with
    | operation _ | visible _ => intro _ h; cases h
    | param p =>
      cases p with
      | argument | center _ | tail => intro _ h; cases h
      | site j =>
        intro q h
        simp only [collect] at h
        split at h
        · obtain rfl := Option.some.inj h
          intro i m
          simpa only [List.mem_singleton.mp m] using ‹ownsSite b j = true›
        · cases h
  | base x =>
    cases x <;> (intro q h i m; first | cases h; cases m | cases h)
  | bottom =>
    intro q h i m
    cases h
    cases m
  | union a c A C =>
    intro q got
    simp only [collect,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
    obtain ⟨l,gotL,r,gotR,rfl⟩ := got
    intro i h
    exact (List.mem_append.mp h).elim (A l gotL i) (C r gotR i)
  | _ => intro _ h; cases h

theorem boolean_condition_iff_every_named_bound (b : Build n) (t : TyTerm (Name (Port n)))
    (s : Nat) (ρ : Port n → Computation) :
    ∀ q, collect b t = some q →
      (Common.Subtype (t.eval Common.model (decode s ρ)) (.base .bool) ↔
        ∀ i ∈ q, Common.Subtype (ρ (.site i)).1 (.base .bool)) := by
  induction t with
  | var k =>
    cases k with
    | operation _ | visible _ => intro _ h; cases h
    | param p =>
      cases p with
      | argument | center _ | tail => intro _ h; cases h
      | site j =>
        intro q h
        simp only [collect] at h
        split at h
        · obtain rfl := Option.some.inj h
          exact ⟨fun ok i m => List.mem_singleton.mp m ▸ ok,fun ok => ok j List.mem_cons_self⟩
        · cases h
  | base x =>
    cases x <;> intro _ h <;> cases h
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => Common.subtype_refl _⟩
  | bottom =>
    intro q h
    cases h
    exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => bottom_subtype _⟩
  | union a c A C =>
    intro q got
    simp only [collect,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
    obtain ⟨l,gotL,r,gotR,rfl⟩ := got
    change Common.Subtype (.union (a.eval Common.model (decode s ρ))
      (c.eval Common.model (decode s ρ))) (.base .bool) ↔ _
    refine (union_le_iff (a.eval Common.model (decode s ρ)) (c.eval Common.model (decode s ρ)) (.base .bool)).trans ?_
    rw [A l gotL,C r gotR]
    constructor
    · rintro ⟨ok,fit⟩ i m
      exact (List.mem_append.mp m).elim (ok i) (fit i)
    · exact fun h => ⟨fun i m => h i (List.mem_append_left _ m),fun i m => h i (List.mem_append_right _ m)⟩
  | _ => intro _ h; cases h

theorem all_collected_types_really_are_boolean_after_narrowing (b : Build n) (t : TyTerm (Name (Port n)))
    (s : Nat) (ρ : Port n → Computation) (q : List Nat) (got : collect b t = some q) :
    Common.Subtype (t.eval Common.model (decode s (narrow q ρ))) (.base .bool) :=
  (boolean_condition_iff_every_named_bound b t s (narrow q ρ) q got).mpr
    (narrow_establishes_every_obligation q ρ)

def appendAll (c : Code n) (s : State n) : Option (State n) := do
  let checks ← collect s.core.internal c.ty
  return {s with booleanSites := s.booleanSites ++ checks}

theorem compound_action_preserves_and_owns_its_ledger (c : Code n) (a z : State n)
    (w : Yulang.I146.C699.Local.Higher.Well a.core) (l : SoundLedger a)
    (got : appendAll c a = some z) : Progress a z ∧ SoundLedger z := by
  simp only [appendAll,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at got
  obtain ⟨q,returned,rfl⟩ := got
  exact ⟨⟨ext_refl _ w,⟨q,rfl⟩⟩,⟨l.1,fun i hit => (List.mem_append.mp hit).elim
    (l.2 i) (recorded_names_have_actual_owners _ _ q returned i)⟩⟩

end Yulang.I146.C702.Guard.Compound
