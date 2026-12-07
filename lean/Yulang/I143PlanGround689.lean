import Yulang.I143FamilyPlanEntry689

/-! Ground a checked mixed tree without collapsing its written arm
forms. The canonical source changes only declaration-table positions.
The type model is proved independently of any success or failure of
the existing infer engine. -/
namespace Yulang.I143.C689.PlanGround
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Plan Leaf Arm Checked minimum rawCondition)
open StructuredKeys (Shape)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
open FamilyBundleGround (key valuation signs)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative infer)

def canonical (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) : Plan n → Resolved 1
  | .leaf a => a.arm.author
    ⟨StructuredTable.resolve v table a.refs.request,StructuredTable.resolve v table a.refs.handler⟩
  | .pair a b => .pair (canonical v table a) (canonical v table b)

def target (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n) : Input 1 :=
  ⟨StructuredTable.decls v table,[],canonical v table p⟩

def first : Plan n → SymbolicCenter.Ref n
  | .leaf a => a.refs.request
  | .pair a _ => first a

theorem admissible (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n) :
    (target v table p).Admissible :=
  StructuredTable.admissible v table (first p)

theorem ground_leaf (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (l : Leaf n)
    (rq : l.refs.request ∈ table) (hd : l.refs.handler ∈ table) (c : Computation) :
    Typing (signs v table) [] (canonical v table (.leaf l)).embed c ↔
      l.lower (valuation v) ∧ Comp.le Common.model (l.minimum (valuation v) (key v)) c := by
  have req := FamilyBundleGround.actual_lookup v table l.refs.request rq
  have hand := FamilyBundleGround.actual_lookup v table l.refs.handler hd
  cases h : l.arm with
  | send =>
    simp only [canonical,h,Arm.author,Leaf.lower,Leaf.minimum,true_and]
    exact ShallowBoundary.lambda_exact _ _ _ _ _ _ _ req hand _
  | literal b =>
    simp only [canonical,h,Arm.author,Leaf.lower,Leaf.minimum]
    exact LiteralResume.lambda_exact _ _ _ _ _ _ _ req hand b _
  | discard =>
    simp only [canonical,h,Arm.author,Leaf.lower,Leaf.minimum,true_and]
    exact DiscardContinuation.lambda_exact _ _ _ _ _ _ _ req hand _

theorem canonical_model (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (src : Checked table t p) (c : Computation) :
    Declarative (target v table p) c ↔
      rawCondition (valuation v) p ∧ Comp.le Common.model (minimum (valuation v) (key v) p) c := by
  change Typing (signs v table) [] (canonical v table p).embed c ↔ _
  induction src generalizing c with
  | @leaf t leaf found =>
    simp only [rawCondition,FamilyObligations.leaf_minimum]
    exact ground_leaf v table leaf (List.mem_of_getElem? found.2.1) (List.mem_of_getElem? found.2.2) _
  | @pair l L r R _ _ ihL ihR =>
    constructor
    · intro typed
      cases typed with
      | pair left right above =>
        have hl := (ihL _).mp left
        have hr := (ihR _).mp right
        exact ⟨⟨hl.1,hr.1⟩,
          ⟨Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨hl.2.1,hr.2.1⟩) above.1,
            Common.rowEmpty_le _⟩⟩
    · rintro ⟨⟨left,right⟩,more⟩
      refine .pair ((ihL _).mpr ⟨left,C679.LetEta.comp_refl _⟩)
        ((ihR _).mpr ⟨right,C679.LetEta.comp_refl _⟩) ?_
      exact ⟨more.1,fun _ h => h.elim False.elim False.elim⟩

theorem exact_commutation (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (src : Checked table t p) (c : Computation) :
    Declarative (target v table p) c ↔
    Typing (FamilyBundle.semantics table (valuation v) (key v)) [] t.embed c :=
  (canonical_model v table p t src c).trans (FamilyObligations.raw_typing table t p src _ _ c).symm

theorem exact_pending_ground (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (pending : FamilyPlanEntry.infer table t = .pending t p) (c : Computation)
    (success : FamilyPlanEntry.consume (FamilyPlanEntry.infer table t) v = some c) (out : Computation) :
    Declarative (target v table p) out ↔ Comp.le Common.model c out := by
  obtain ⟨o,eq⟩ := (FamilyPlanEntry.pending_exact_at_ground table t p pending v c).mp success
  obtain ⟨_,src,_⟩ := FamilyPlanEntry.infer_pending table t t p pending
  rw [eq,canonical_model _ _ _ _ src]
  exact ⟨And.right,fun more => ⟨FamilyObligations.all_keep_conditions _ _ o,more⟩⟩

theorem actual_ground_after_pending (v : Fin n → Shape) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (pending : FamilyPlanEntry.infer table t = .pending t p) (c : Computation)
    (success : FamilyPlanEntry.consume (FamilyPlanEntry.infer table t) v = some c)
    (checked : DirectReceipt.checked (target v table p) = true) :
    PipelineImage.Image (infer (target v table p)) c :=
  DirectReceipt.readback _ (admissible v table p) checked c
    ((exact_pending_ground v table p t pending c success c).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C689.PlanGround
