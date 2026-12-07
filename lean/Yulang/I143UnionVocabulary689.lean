import Yulang.I143VocabularyPlan689

/-! The canonical primitive-union vocabulary instantiates the general
grounding interface. It proves type and source agreement for the union
witness independently of a legacy solver's success. -/
namespace Yulang.I143.C689.UnionVocabulary
open Yulang.I143.C687
open CommonEffectRequestGeneration (typeWellKinded Declaration)
open Yulang.Inference (Base)
open BaseUnionCode (Mask KeyClass)
open GroundVocabulary (Vocabulary)
open Core.PresenceGeneration (TyTerm)

theorem union_well_kind (xs : List Base) :
    typeWellKinded ((BaseUnionOrder.term xs).rename
      (Sum.inl : Empty → Empty ⊕ Fin 0)) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change (true && typeWellKinded ((BaseUnionOrder.term rest).rename
      (Sum.inl : Empty → Empty ⊕ Fin 0))) = true
    rw [ih]
    rfl

def vocabulary : Vocabulary Mask where
  type := Mask.ty
  term := Mask.term
  key := fun x => (KeyClass.mk x.1 x.2).key
  key_injective := by
    intro x y eq
    have same := BaseUnionCode.key_inj _ _ eq
    exact Prod.ext (congrArg KeyClass.declaration same) (congrArg KeyClass.value same)
  model x := BaseUnionOrder.eval_term x.items
  reflect := BaseUnionCode.semantic_iff
  wellKinded _ m := by
    unfold FixedSend.operation Declaration.wellKinded
    change (true && typeWellKinded ((BaseUnionOrder.term m.items).rename
      (Sum.inl : Empty → Empty ⊕ Fin 0))) = true
    rw [union_well_kind]
    rfl

end Yulang.I143.C689.UnionVocabulary
