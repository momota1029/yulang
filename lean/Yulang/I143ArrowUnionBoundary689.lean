import Yulang.I143GuardedUnionBridge689
import Yulang.I143FiniteUnionReduction689

/-! Precisely localize the next legacy proof obligation: a lower-side
arrow can contain a union in its contravariant argument. The model
reduces that part to one upper-union comparison; splitting it into
two alternative comparisons would lose actual solutions. -/
namespace Yulang.I143.C689.ArrowUnionBoundary
open Common (Ty Row Subtype rowEmpty rowLe)

theorem contravariant_union (A B R D S : Ty) (P Q U V : Row) :
    Subtype (Common.arrow (.union A B) P R Q) (Common.arrow D U S V) ↔
      Subtype D (.union A B) ∧ rowLe U P ∧ Subtype R S ∧ rowLe Q V :=
  Common.common_arrow_iff _ _ _ _ _ _ _ _

theorem impossible_disjunctive_rewrite :
    let j := BaseUnionOrder.ty [.bool,.int]
    let R : Ty := .base .unit
    Subtype (Common.arrow (.union (.base .bool) (.base .int)) rowEmpty R rowEmpty)
      (Common.arrow j rowEmpty R rowEmpty) ∧
    ¬ (Subtype j (.base .bool) ∨ Subtype j (.base .int)) := by
  dsimp only
  have contrast := FiniteUnionReduction.not_right_split
  exact ⟨(contravariant_union _ _ _ _ _ _ _ _ _).mpr
      ⟨contrast.1,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩,contrast.2⟩

end Yulang.I143.C689.ArrowUnionBoundary
