import Yulang.GeneralDeclarativeI65I74G12DefaultMeaning526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (MixedRhs401 evaluateMixedRhs401 evaluateMixedArg401 evaluateMixedArgs401
  mixedRhsNeeds401 mixedArgNeeds401 mixedArgsNeeds401)
open CommonDeclaredNominalInspection (Kind)
open CommonNominalFullCarrier (Ty)

def projectForKind526 : Kind → Ty × Common.Row → Ty ⊕ Common.Row
  | .value => Sum.inl ∘ Prod.fst
  | .row => Sum.inr ∘ Prod.snd

def AgreeOnProjections526 {leaf : Kind → Nat → Type}
    (l r : ∀ k n, leaf k n → Option (Ty × Common.Row)) (needs : List (Nat × Kind)) : Prop :=
  ∀ k n, (n,k) ∈ needs → ∀ x,
    (l k n x).map (projectForKind526 k) = (r k n x).map (projectForKind526 k)

theorem the_typed_evaluation_uses_only_its_own_needed_kind_projections526
    {s : GeneralDeclarativeI65.State} {leaf : Kind → Nat → Type}
    {c : Bool} {p : GeneralDeclarationPatterns.Pattern}
    (l r : ∀ k n, leaf k n → Option (Ty × Common.Row)) (t : MixedRhs401 s leaf c p)
    (agreement : AgreeOnProjections526 l r (mixedRhsNeeds401 t)) :
    evaluateMixedRhs401 l t = evaluateMixedRhs401 r t := by
  revert agreement
  refine MixedRhs401.rec
    (motive_1 := fun _ _ t => AgreeOnProjections526 l r (mixedRhsNeeds401 t) →
      evaluateMixedRhs401 l t = evaluateMixedRhs401 r t)
    (motive_2 := fun _ _ _ t => AgreeOnProjections526 l r (mixedArgNeeds401 t) →
      evaluateMixedArg401 l t = evaluateMixedArg401 r t)
    (motive_3 := fun _ _ _ t => AgreeOnProjections526 l r (mixedArgsNeeds401 t) →
      evaluateMixedArgs401 l t = evaluateMixedArgs401 r t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro c n slot ok
    have h := ok .value n (by simp [mixedRhsNeeds401]) slot
    change (l .value n slot).map Prod.fst = (r .value n slot).map Prod.fst
    have x := congrArg (Option.map (Sum.elim id (fun _ => (.bottom : Ty)))) h
    simpa [projectForKind526, Option.map_map, Function.comp_def] using x
  · intro c p q label a b ha hb ok
    rw [evaluateMixedRhs401,evaluateMixedRhs401,
      ha (fun k n hit => ok k n (List.mem_append.mpr (.inl hit))),
      hb (fun k n hit => ok k n (List.mem_append.mpr (.inr hit)))]
  · intro c p label a ha ok
    rw [evaluateMixedRhs401,evaluateMixedRhs401,ha ok]
  · intro c p q a b ha hb ok
    rw [evaluateMixedRhs401,evaluateMixedRhs401,
      ha (fun k n hit => ok k n (List.mem_append.mpr (.inl hit))),
      hb (fun k n hit => ok k n (List.mem_append.mpr (.inr hit)))]
  · intro ps c params n use kinds exacts a ha ok
    rw [evaluateMixedRhs401,evaluateMixedRhs401,ha ok]
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro c p q n use primitive a b ha hb ok
    rw [evaluateMixedRhs401,evaluateMixedRhs401,
      ha (fun k n hit => ok k n (List.mem_append.mpr (.inl hit))),
      hb (fun k n hit => ok k n (List.mem_append.mpr (.inr hit)))]
  · intro param c n kind mode slot ok
    exact ok .value n (by simp [mixedArgNeeds401]) slot
  · intro param c n kind mode slot ok
    exact ok .value n (by simp [mixedArgNeeds401]) slot
  · intro param c n kind mode slot ok
    exact ok .row n (by simp [mixedArgNeeds401]) slot
  · intro param c n kind mode slot ok
    exact ok .row n (by simp [mixedArgNeeds401]) slot
  · intro param pat c kind compound child ih ok
    rw [evaluateMixedArg401,evaluateMixedArg401,ih ok]
  · intros; rfl
  · intro c a b p ps first rest hf hr ok
    rw [evaluateMixedArgs401,evaluateMixedArgs401,
      hf (fun k n hit => ok k n (List.mem_append.mpr (.inl hit))),
      hr (fun k n hit => ok k n (List.mem_append.mpr (.inr hit)))]

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
