import Yulang.I143FullySharedEnvelope681

/-! The same concrete envelope works for every binder-identity pattern
of these three positions. This shape theorem does not eliminate an
arbitrary expression or change the general inference contract. -/
namespace Yulang.I143.C681.AxisEnvelope

open Common (Ty Row Subtype arrow)
open Yulang.I143.C680
open OrderedArrowMeet (atAxes envelope)
open Yulang.I143.C679.NoFiniteProbes (varying)

theorem all_identities (i j k : Fin n) (ri ro : Row) (r U : Ty) :
    (∀ ls, Subtype (atAxes i j k ri ro r ls) U) ↔ Subtype (envelope ri ro r) U := by
  by_cases distinct : i ≠ j
  · exact OrderedArrowMeet.universal i j k distinct ri ro r U
  · have same : i = j := Classical.byContradiction distinct
    subst j
    by_cases resultSeparate : i ≠ k
    · exact (RepeatedPartial.independent_lowering i k resultSeparate ri ro r U).trans
        (ConcreteEnvelope.least U r ri ro)
    · have sameResult : i = k := Classical.byContradiction resultSeparate
      subst k
      have generalise : (∀ ls, Subtype (atAxes i i i ri ro r ls) U) ↔
          ∀ a, Subtype (arrow (varying a) ri r ro) U :=
        ⟨fun all a => all (fun _ => a),fun all ls => all (ls i)⟩
      exact generalise.trans (FullySharedEnvelope.least U r ri ro)

end Yulang.I143.C681.AxisEnvelope
