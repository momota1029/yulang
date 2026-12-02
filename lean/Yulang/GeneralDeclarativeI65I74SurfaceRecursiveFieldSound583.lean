import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveSolvedView583

/-! Semantic soundness of the two supported syntax cases. A successful
decode cannot drop another field or quiet an arbitrary union branch. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace SolvedView583

open RegularValueTypes

def single (name : Nat) (child : Fin 3) : SolvedLayer :=
  .record name (.inl child) .emptyRecord

def duplicateSingle (name : Nat) (child : Fin 3) : SolvedLayer :=
  .union (.union (single name child) (.union (single name child) .bottom))
    (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom))

theorem singleton_field_accepts_exact_supported_layers
    (l : SolvedLayer) (name : Nat) (child : Fin 3) :
    singletonField l = some (name,child) ↔
      l = single name child ∨ l = duplicateSingle name child := by
  constructor
  · intro read
    unfold singletonField at read
    split at read
    next found next =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      exact Or.inl rfl
    next found next found' next' =>
      split at read
      next e =>
        obtain ⟨sameName,sameChild⟩ := e
        subst found'
        subst next'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
        exact Or.inr rfl
      next => contradiction
    next => contradiction
  · rintro (rfl | rfl)
    · rfl
    · simp [singletonField,duplicateSingle,single]

theorem singleton_field_preserves_the_type_at_any_assignment
    (l : SolvedLayer) (name : Nat) (child : Fin 3)
    (read : singletonField l = some (name,child))
    (assignment : (Fin 3 ⊕ Unit) → StructuralBase.Ty Unit) :
    StructuralBase.Subtype rowLe (l.eval assignment) ((single name child).eval assignment) ∧
      StructuralBase.Subtype rowLe ((single name child).eval assignment) (l.eval assignment) := by
  rcases (singleton_field_accepts_exact_supported_layers l name child).mp read with rfl | rfl
  · exact ⟨.refl _,.refl _⟩
  · dsimp only [duplicateSingle,Layer.eval]
    constructor
    · have neutral : StructuralBase.Subtype rowLe (.inter .bottom .top)
          ((single name child).eval assignment) := .trans (.interLeft _ _) (.bottom _)
      exact .unionElim (.unionElim (.refl _) (.unionElim (.refl _) (.bottom _)))
        (.unionElim neutral (.unionElim neutral (.bottom _)))
    · exact .trans (.unionLeft _ _) (.unionLeft _ _)

end SolvedView583
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
