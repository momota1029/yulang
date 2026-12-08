import Yulang.I145NumberedRowsC696

namespace Yulang.I145.C696.Readback.Escaping
open Yulang.I144
open CommonEffectRequestGeneration (Computation)
open C690.Interface (Typed)
open Core.PresenceGeneration (Comp)
open Yulang.I143.C679.LetEta (pure)
open C692.PolyControls (escaping)

theorem inner_specialization {a b : Computation} (v : Fin 1 → Common.Ty)
    (below : Comp.le Common.model (instanceAt v a) (instanceAt v b)) :
    Common.Subtype b.1 a.1 ∧ Common.Subtype a.1 b.1 := by
  have outer := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp below.1
  have head := ((Common.common_pair_iff _ _ _ _).mp outer.2.2.1).1
  have inner := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp head
  exact ⟨inner.1,inner.2.2.1⟩

/-- No single choice of the private value-and-row slot has the same
upward closure as the generalized existing code. Family valuation is
held fixed and can be arbitrary. -/
theorem fixed_instantiation_does_not_cover (v : Fin 1 → Common.Ty) (a : Computation) :
    ¬ ∀ out, Typed escaping v out → Comp.le Common.model (instanceAt v a) out := by
  intro all
  let integer : Computation := pure (.base .int)
  let boolean : Computation := pure (.base .bool)
  have first := inner_specialization v (all _ (instance_is_typed v integer))
  have last := inner_specialization v (all _ (instance_is_typed v boolean))
  have wrong : Common.Subtype (.base .int) (.base .bool) :=
    Common.subtype_trans first.1 last.2
  exact (by decide : Inference.Base.int ≠ .bool)
    ((Yulang.I143.C689.BaseOrder.base_iff _ _).mp wrong)

end Yulang.I145.C696.Readback.Escaping
