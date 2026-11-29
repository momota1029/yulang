import Yulang.GeneralDeclarativeI65I74MaskedWhereCenter494

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open CommonNominalFullCarrier (Equivalent mask)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_symm eqv_trans)

def oneNameAlwaysReadsCenterMask495 (s : I72.State) (center label name : Nat) : Prop :=
  ∀ m : I72.Model, Fits s m →
    Equivalent (mask [label] (m.assignment center).1) (m.assignment name).1

/-- The pair keeps every other logical value fixed, and the actual
parent center is not its own residual. Therefore no *fixed* name
in these ordinary assignments gives the masked center in all fits.
This does not rule out a sound future extension of the State. -/
theorem same_endpoints_with_no_named_center_residual495 {s : I72.State}
    (center label : Nat) (left right : I72.Model)
    (fLeft : Fits s left) (fRight : Fits s right)
    (agreement : ∀ name, name ≠ center → left.assignment name = right.assignment name)
    (masksApart : ¬ Equivalent (mask [label] (left.assignment center).1)
      (mask [label] (right.assignment center).1))
    (selfNotTail : ¬ Equivalent (mask [label] (left.assignment center).1)
      (left.assignment center).1) :
    ¬ ∃ name, oneNameAlwaysReadsCenterMask495 s center label name := by
  rintro ⟨name,all⟩
  by_cases isCenter : name = center
  · subst name
    exact selfNotTail (all left fLeft)
  · have l := all left fLeft
    have r := all right fRight
    rw [agreement name isCenter] at l
    exact masksApart (eqv_trans l (eqv_symm r))

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
