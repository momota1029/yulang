import Yulang.CommonNominalFullConstructors

namespace Yulang.G21OriginalKind535
open CommonNominalFullCarrier (Ty Equivalent)

theorem actual_full_carrier_equivalence_does_not_force_literal_value_identity540 :
    Equivalent (.base .int : Ty) (.union (.base .int) (.base .int)) ∧
      (.base .int : Ty) ≠ .union (.base .int) (.base .int) := by
  refine ⟨⟨?_,?_⟩,fun impossible => by cases impossible⟩
  · intro d
    change CommonNominalFullDemand.ProducerLe Common.rowLe (.base .int)
      (.union (.base .int) (.base .int))
    exact CommonNominalFullDemand.producerLe_union_left _ _
  · intro d
    change CommonNominalFullDemand.ProducerLe Common.rowLe
      (.union (.base .int) (.base .int)) (.base .int)
    exact (CommonNominalFullDemand.producerLe_union_iff _ _ _).mpr
      ⟨CommonNominalFullDemand.producerLe_refl _,CommonNominalFullDemand.producerLe_refl _⟩

end Yulang.G21OriginalKind535
