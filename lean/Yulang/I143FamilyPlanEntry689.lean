import Yulang.I143FamilyObligations689

/-! The mixed symbolic outer entry installs only unconditional plans.
It holds any correlated or literal-bound obligation for later. A
structural ground valuation checks all original leaves simultaneously;
no checked sibling can cause an unvalidated leaf to be returned. -/
namespace Yulang.I143.C689.FamilyPlanEntry
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Plan Leaf Arm readPlan obligations minimum)
open StructuredKeys (Shape specialise)
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.Inference (Base)

def staticReady : Plan n → Bool
  | .leaf l =>
    match l.arm with
    | .literal _ => false
    | _ => decide (l.refs.request = l.refs.handler)
  | .pair a b => staticReady a && staticReady b

private theorem base_not_bottom (b : Base) :
    ¬ Subtype (.base b) .bottom := by
  intro h
  have no := (MixedFamilyLimits.bottom_test (.base b)).mp h
  contradiction

theorem static_exact (p : Plan n) :
    staticReady p = true ↔ ∀ v, obligations v p := by
  induction p with
  | leaf l =>
    cases h : l.arm with
    | send | discard =>
      simp only [staticReady,h,obligations,FamilyObligations.Leaf.lower,and_true,decide_eq_true_eq]
      exact (SymbolicCenter.same_name_exact _ _).symm
    | literal b =>
      simp only [staticReady,h,obligations,FamilyObligations.Leaf.lower,reduceCtorEq,false_iff]
      intro all
      exact base_not_bottom b (all (fun _ => .bottom)).2
  | pair a b ha hb =>
    simp only [staticReady,Bool.and_eq_true,ha,hb,obligations]
    exact ⟨fun ⟨w,z⟩ v => ⟨w v,z v⟩,fun all => ⟨fun v => (all v).1,fun v => (all v).2⟩⟩

def lowerCheck (b : Base) : Shape → Bool
  | .atom a => decide (b = a)
  | _ => false

theorem lower_exact (b : Base) (a : Shape) : lowerCheck b a = true ↔ Subtype (.base b) a.ty := by
  cases a with
  | atom a => simpa [lowerCheck,Shape.ty] using (BaseOrder.base_iff b a).symm
  | pair x y =>
    simp only [lowerCheck,reduceCtorEq,false_iff]
    intro wrong
    have e := StructuredKeys.head_of_le (.atom b) (.pair x y) wrong
    contradiction
  | arrow x y =>
    simp only [lowerCheck,reduceCtorEq,false_iff]
    intro wrong
    have e := StructuredKeys.head_of_le (.atom b) (.arrow x y) wrong
    contradiction

def leafCheck (v : Fin n → Shape) (l : Leaf n) : Bool :=
  decide ((specialise v l.refs.request).key = (specialise v l.refs.handler).key) &&
    match l.arm with
    | .literal b => lowerCheck b (v l.refs.handler.center)
    | _ => true

def groundReady (v : Fin n → Shape) : Plan n → Bool
  | .leaf l => leafCheck v l
  | .pair a b => groundReady v a && groundReady v b

theorem leaf_check (v : Fin n → Shape) (l : Leaf n) :
    leafCheck v l = true ↔ obligations (FamilyBundleGround.valuation v) (.leaf l) := by
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq,obligations,SymbolicResidual.Alias.Holds,
    StructuredKeys.faithful]
  apply and_congr_right
  intro _
  cases h : l.arm <;> simp only [h,FamilyObligations.Leaf.lower]
  exact lower_exact _ _

theorem ground_exact (v : Fin n → Shape) (p : Plan n) :
    groundReady v p = true ↔ obligations (FamilyBundleGround.valuation v) p := by
  induction p with
  | leaf l => exact leaf_check v l
  | pair a b ha hb => simp only [groundReady,Bool.and_eq_true,ha,hb,obligations]

inductive Outcome (n : Nat) where
  | symbolic : Plan n → Outcome n
  | pending : Resolved 1 → Plan n → Outcome n
  | outside : Resolved 1 → Outcome n

def infer (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) : Outcome n :=
  match readPlan table t with
  | none => .outside t
  | some q => if staticReady q.val then .symbolic q.val else .pending t q.val

theorem infer_ready (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : infer table t = .symbolic p) : FamilyObligations.Checked table t p ∧ staticReady p = true := by
  cases found : readPlan table t with
  | none => simp [infer,found] at h
  | some q =>
    by_cases yes : staticReady q.val = true
    · have eq : q.val = p := by simpa [infer,found,yes] using h
      exact ⟨eq ▸ q.property,eq ▸ yes⟩
    · simp [infer,found,yes] at h

theorem infer_pending (table : List (SymbolicCenter.Ref n)) (t orig : Resolved 1) (p : Plan n)
    (h : infer table t = .pending orig p) :
    orig = t ∧ FamilyObligations.Checked table t p ∧ staticReady p = false := by
  cases found : readPlan table t with
  | none => simp [infer,found] at h
  | some q =>
    cases yes : staticReady q.val
    · have data : t = orig ∧ q.val = p := by simpa [infer,found,yes] using h
      exact ⟨data.1.symm,data.2 ▸ q.property,data.2 ▸ yes⟩
    · simp [infer,found,yes] at h

def consume (before : Outcome n) (v : Fin n → Shape) : Option Computation :=
  match before with
  | .pending _ p =>
    if groundReady v p then some (minimum (FamilyBundleGround.valuation v) (FamilyBundleGround.key v) p) else none
  | _ => none

theorem pending_exact_at_ground (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : infer table t = .pending t p) (v : Fin n → Shape) (c : Computation) :
    consume (infer table t) v = some c ↔
      obligations (FamilyBundleGround.valuation v) p ∧
      c = minimum (FamilyBundleGround.valuation v) (FamilyBundleGround.key v) p := by
  simp only [h,consume,← ground_exact v p]
  cases ready : groundReady v p <;> simp only [Bool.false_eq_true,ite_false,reduceCtorEq,
    false_and,ite_true,Option.some.injEq,true_and,eq_comm]

theorem consumed_typed (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : infer table t = .pending t p) (v : Fin n → Shape) (c : Computation)
    (got : consume (infer table t) v = some c) :
    Typing (FamilyBundle.semantics table (FamilyBundleGround.valuation v) (FamilyBundleGround.key v)) [] t.embed c := by
  obtain ⟨o,eq⟩ := (pending_exact_at_ground table t p h v c).mp got
  have checked := (infer_pending table t t p h).2.1
  exact (FamilyObligations.raw_typing table t p checked _ _ _).mpr
    ⟨FamilyObligations.all_keep_conditions _ p o,eq.symm ▸ C679.LetEta.comp_refl _⟩

end Yulang.I143.C689.FamilyPlanEntry
