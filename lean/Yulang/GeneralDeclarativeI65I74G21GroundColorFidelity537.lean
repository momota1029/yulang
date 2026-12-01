import Yulang.GeneralDeclarativeI65I74G21GroundTypedLeaf537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open CommonNominalFullCarrier (Subtype subtype_trans)

private theorem base_le_implies_same_base537 {a b : Inference.Base}
    (m : Subtype (.base a) (.base b)) : a = b := by
  have atZero := m 0
  change CommonNominalFullDemand.ProducerLe Common.rowLe (.base a) (.base b) at atZero
  have sees := (CommonNominalFullDemand.producerLe_iff_probe _ _).mp atZero 0
    ⟨fun _ => .bottom,fun _ => []⟩ (.base b) rfl
  cases sees
  rfl

theorem ground_color_is_unique_in_the_same_old_model537
    {m : Model} {o : ObservedOperand537} {c d : GroundColor537}
    (one : GroundMeaning537 m o c) (two : GroundMeaning537 m o d) : c = d := by
  cases c with
  | valueBase b =>
    cases d with
    | valueBase e =>
      obtain ⟨s,w,first⟩ := one
      obtain ⟨t,z,last⟩ := two
      have same := w.symm.trans z
      injection same with point
      injection point with wrapped
      injection wrapped with term
      subst t
      exact congrArg GroundColor537.valueBase (base_le_implies_same_base537 (subtype_trans first.2 last.1))
    | emptyEffect =>
      obtain ⟨_,w,_⟩ := one
      obtain ⟨_,z,_⟩ := two
      cases w.symm.trans z
  | emptyEffect =>
    cases d with
    | valueBase e =>
      obtain ⟨_,w,_⟩ := one
      obtain ⟨_,z,_⟩ := two
      cases w.symm.trans z
    | emptyEffect => rfl

theorem alternate_exact_ground_wires_cannot_change_the_color_in_a_fitted_state537
    {s : State} {o : ObservedOperand537} {w z : GroundLeafWire537}
    (first : checkGroundLeaf537 s o w = true) (last : checkGroundLeaf537 s o z = true)
    (m : Model) (fit : Fits s m) : w.color = z.color :=
  ground_color_is_unique_in_the_same_old_model537
    (exact_typed_ground_leaf_is_valid_in_all_old_fits537 first m fit)
    (exact_typed_ground_leaf_is_valid_in_all_old_fits537 last m fit)

end Yulang.G21OriginalKind535
