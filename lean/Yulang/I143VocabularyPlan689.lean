import Yulang.I143GroundVocabulary689

/-! Exact canonical source projection through any verified vocabulary.
Grounding is syntax construction and uses the original resolved
references; the legacy solver and its readback check remain separate. -/
namespace Yulang.I143.C689.VocabularyPlan
open Yulang.I143.C687
open Yulang.I143.C688
open FamilyObligations (Plan Leaf Arm Checked minimum rawCondition)
open GroundVocabulary (Vocabulary value encode signatures)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp)
variable {α : Type} [DecidableEq α]
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative infer)

def canonical (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) : Plan n → Resolved 1
  | .leaf a => a.arm.author
    ⟨GroundVocabulary.resolve v table a.refs.request,GroundVocabulary.resolve v table a.refs.handler⟩
  | .pair a b => .pair (canonical A v table a) (canonical A v table b)

def target (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) (p : Plan n) : Input 1 :=
  ⟨GroundVocabulary.declarations A v table,[],canonical A v table p⟩

def first : Plan n → SymbolicCenter.Ref n
  | .leaf a => a.refs.request
  | .pair a _ => first a

theorem admissible (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) (p : Plan n) :
    (target A v table p).Admissible :=
  GroundVocabulary.well_formed A v table

theorem ground_leaf (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) (l : Leaf n)
    (rq : l.refs.request ∈ table) (hd : l.refs.handler ∈ table) (c : Computation) :
    Typing (signatures A v table) [] (canonical A v table (.leaf l)).embed c ↔
      l.lower (value A v) ∧ Comp.le Common.model (l.minimum (value A v) (encode A v)) c := by
  have req := GroundVocabulary.signature_found A v table l.refs.request rq
  have hand := GroundVocabulary.signature_found A v table l.refs.handler hd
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

theorem canonical_model (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (src : Checked table t p) (c : Computation) :
    Declarative (target A v table p) c ↔
      rawCondition (value A v) p ∧ Comp.le Common.model (minimum (value A v) (encode A v) p) c := by
  change Typing (signatures A v table) [] (canonical A v table p).embed c ↔ _
  induction src generalizing c with
  | @leaf t leaf found =>
    simp only [rawCondition,FamilyObligations.leaf_minimum]
    exact ground_leaf A v table leaf (List.mem_of_getElem? found.2.1) (List.mem_of_getElem? found.2.2) _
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

theorem exact_commutation (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n)) (p : Plan n)
    (t : Resolved 1) (src : Checked table t p) (c : Computation) :
    Declarative (target A v table p) c ↔
    Typing (FamilyBundle.semantics table (value A v) (encode A v)) [] t.embed c :=
  (canonical_model A v table p t src c).trans (FamilyObligations.raw_typing table t p src _ _ c).symm

theorem grounded_principal (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n))
    (p : Plan n) (t : Resolved 1) (src : Checked table t p)
    (model : FamilyObligations.obligations (value A v) p) (out : Computation) :
    Declarative (target A v table p) out ↔ Comp.le Common.model (minimum (value A v) (encode A v) p) out := by
  rw [canonical_model A v table p t src]
  exact ⟨And.right,fun sub => ⟨FamilyObligations.all_keep_conditions _ _ model,sub⟩⟩

theorem actual_checked_minimum (A : Vocabulary α) (v : Fin n → α) (table : List (SymbolicCenter.Ref n))
    (p : Plan n) (t : Resolved 1) (src : Checked table t p) (model : FamilyObligations.obligations (value A v) p)
    (cert : DirectReceipt.checked (target A v table p) = true) :
    PipelineImage.Image (infer (target A v table p)) (minimum (value A v) (encode A v) p) :=
  DirectReceipt.readback _ (admissible A v table p) cert _
    ((grounded_principal A v table p t src model _).mpr (C679.LetEta.comp_refl _))

end Yulang.I143.C689.VocabularyPlan
