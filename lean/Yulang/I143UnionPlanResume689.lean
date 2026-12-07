import Yulang.I143UnionVocabulary689

/-! Exact second-stage checker for finite primitive-union valuations.
This is a work-only checked result, not a claim that the frozen legacy
infer returns the same alternative. Every leaf is checked before the
new result is emitted. -/
namespace Yulang.I143.C689.UnionPlanResume
open Yulang.I143.C687
open Yulang.I143.C688
open BaseUnionCode (Mask)
open FamilyObligations (Plan Leaf obligations minimum)
open UnionVocabulary (vocabulary)
open GroundVocabulary (value encode)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)

def leafCheck (v : Fin n → Mask) (l : Leaf n) : Bool :=
  decide (encode vocabulary v l.refs.request = encode vocabulary v l.refs.handler) &&
  match l.arm with
  | .literal b => (v l.refs.handler.center).has b
  | _ => true

def check (v : Fin n → Mask) : Plan n → Bool
  | .leaf l => leafCheck v l
  | .pair a b => check v a && check v b

theorem leaf_exact (v : Fin n → Mask) (l : Leaf n) :
    leafCheck v l = true ↔ obligations (value vocabulary v) (.leaf l) := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,obligations,SymbolicResidual.Alias.Holds]
  rw [GroundVocabulary.exact_family_equality vocabulary v l.refs.request l.refs.handler]
  apply and_congr_right
  intro _
  cases h : l.arm with
  | send | discard => simp only [h,FamilyObligations.Leaf.lower]
  | literal b =>
    simp only [h,FamilyObligations.Leaf.lower]
    exact (BaseUnionCode.items_exact _ _).symm.trans (BaseUnionOrder.contains_base _ _).symm

theorem check_exact (v : Fin n → Mask) (p : Plan n) :
    check v p = true ↔ obligations (value vocabulary v) p := by
  induction p with
  | leaf l => exact leaf_exact v l
  | pair a b ha hb => simp only [check,Bool.and_eq_true,ha,hb,obligations]

structure GroundResult where
  core : Input 1
  minimal : Computation

def ready (table : List (SymbolicCenter.Ref n)) (v : Fin n → Mask) (p : Plan n) : GroundResult :=
  ⟨VocabularyPlan.target vocabulary v table p,minimum (value vocabulary v) (encode vocabulary v) p⟩

def resume (table : List (SymbolicCenter.Ref n)) (v : Fin n → Mask) :
    FamilyPlanEntry.Outcome n → Option GroundResult
  | .pending _ p => if check v p then some (ready table v p) else none
  | _ => none

theorem checked_output (v : Fin n → Mask) (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (p : Plan n) (prior : FamilyPlanEntry.infer table t = .pending t p) (z : GroundResult) :
    resume table v (FamilyPlanEntry.infer table t) = some z ↔
      obligations (value vocabulary v) p ∧ z = ready table v p := by
  rw [prior]
  simp only [resume,← check_exact v p]
  cases check v p <;> simp [eq_comm]

theorem returns_principal (v : Fin n → Mask) (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (p : Plan n) (prior : FamilyPlanEntry.infer table t = .pending t p)
    (z : GroundResult) (ret : resume table v (FamilyPlanEntry.infer table t) = some z) :
    z.core.Admissible ∧ ∀ out : Computation, Declarative z.core out ↔ Comp.le Common.model z.minimal out := by
  obtain ⟨models,eq⟩ := (checked_output v table t p prior z).mp ret
  obtain ⟨_,source,_⟩ := FamilyPlanEntry.infer_pending table t t p prior
  subst z
  exact ⟨VocabularyPlan.admissible vocabulary v table p,
    VocabularyPlan.grounded_principal vocabulary v table p t source models⟩

end Yulang.I143.C689.UnionPlanResume
