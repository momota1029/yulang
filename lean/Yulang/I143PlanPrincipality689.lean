import Yulang.I143AnchoredFamily689

/-! Decoding is complete for the independently stated source shapes
and lookup facts. This closes checked-scope principality for the mixed
tree: parametric output dominates every instance; deferred output has
exact models and is consumed only with a satisfying valuation. -/
namespace Yulang.I143.C689.PlanPrincipality
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Checked Plan Leaf obligations value minimum readPlan)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Common (Ty)
open Core.PresenceGeneration (Comp)

theorem read_complete (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : Checked table t p) :
    ∃ out, readPlan table t = some out ∧ out.val = p := by
  induction h with
  | @leaf t l auth =>
    have yes := (FamilyObligations.leaf_exact table t l).mpr auth
    have form := auth.1
    subst t
    have ex : readPlan table l.source = some ⟨.leaf l,.leaf auth⟩ := by
      rcases l with ⟨refs,arm⟩
      cases arm <;> simp only [Leaf.source,FamilyObligations.Arm.author,SymbolicEntry.author,
        PendingInterval.author,PureArmEntry.author] at yes ⊢
      all_goals
        simp only [readPlan]
        split
        · rename_i other h
          have same := Option.some.inj (h.symm.trans yes)
          subst other
          rfl
        · rename_i no
          rw [yes] at no
          contradiction
    exact ⟨_,ex,rfl⟩
  | @pair l a r b _ _ ihL ihR =>
    obtain ⟨L,left,leftEq⟩ := ihL
    obtain ⟨R,right,rightEq⟩ := ihR
    exact ⟨⟨.pair L.val R.val,.pair L.property R.property⟩,
      by simp [readPlan,left,right],by simp only [leftEq,rightEq]⟩

theorem source_uniqueness (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (a b : Plan n)
    (x : Checked table t a) (y : Checked table t b) : a = b := by
  obtain ⟨r,rh,ra⟩ := read_complete table t a x
  obtain ⟨s,sh,sb⟩ := read_complete table t b y
  have eq := Option.some.inj (rh.symm.trans sh)
  exact ra.symm.trans ((congrArg Subtype.val eq).trans sb)

theorem exact_ready (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n) :
    FamilyPlanEntry.infer table t = .symbolic p ↔ Checked table t p ∧ ∀ v, obligations v p := by
  constructor
  · intro h
    have got := FamilyPlanEntry.infer_ready table t p h
    exact ⟨got.1,(FamilyPlanEntry.static_exact p).mp got.2⟩
  · rintro ⟨independent,values⟩
    obtain ⟨out,found,chosen⟩ := read_complete table t p independent
    have yes := (FamilyPlanEntry.static_exact p).mpr values
    simp [FamilyPlanEntry.infer,found,chosen,yes]

theorem exact_pending (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n) :
    FamilyPlanEntry.infer table t = .pending t p ↔ Checked table t p ∧ ¬ ∀ v, obligations v p := by
  constructor
  · intro h
    have saved := FamilyPlanEntry.infer_pending table t t p h
    exact ⟨saved.2.1,fun all => Bool.noConfusion (saved.2.2.symm.trans ((FamilyPlanEntry.static_exact p).mpr all))⟩
  · rintro ⟨independent,notAll⟩
    obtain ⟨out,found,chosen⟩ := read_complete table t p independent
    have no : ¬ FamilyPlanEntry.staticReady p = true := fun x => notAll ((FamilyPlanEntry.static_exact p).mp x)
    simp [FamilyPlanEntry.infer,found,chosen,no]

theorem symbolic_principal (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : FamilyPlanEntry.infer table t = .symbolic p)
    (v : Fin n → Ty) (key : SymbolicCenter.Ref n → Nat) (out : Computation) :
    Typing (FamilyBundle.semantics table v key) [] t.embed out ↔ Comp.le Common.model (minimum v key p) out := by
  obtain ⟨scope,always⟩ := (exact_ready table t p).mp h
  rw [FamilyObligations.raw_typing table t p scope]
  exact ⟨And.right,fun more => ⟨FamilyObligations.all_keep_conditions _ _ (always v),more⟩⟩

theorem pending_principal_after_value (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (p : Plan n)
    (h : FamilyPlanEntry.infer table t = .pending t p) (v : Fin n → StructuredKeys.Shape)
    (c : Computation) (consume : FamilyPlanEntry.consume (FamilyPlanEntry.infer table t) v = some c)
    (out : Computation) :
    Typing (FamilyBundle.semantics table (FamilyBundleGround.valuation v) (FamilyBundleGround.key v)) [] t.embed out ↔
      Comp.le Common.model c out := by
  obtain ⟨holds,eq⟩ := (FamilyPlanEntry.pending_exact_at_ground table t p h v c).mp consume
  have scope := ((exact_pending table t p).mp h).1
  rw [eq,FamilyObligations.raw_typing table t p scope]
  exact ⟨And.right,fun more => ⟨FamilyObligations.all_keep_conditions _ _ holds,more⟩⟩

end Yulang.I143.C689.PlanPrincipality
