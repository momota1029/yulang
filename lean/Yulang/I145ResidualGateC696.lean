import Yulang.I145ReadbackGapC696

/-! The residual-admission component, not the final inference entry.
No arbitrary semantic function can be promoted by the proof below:
promotion still needs a concrete checked readback from the public codec.-/
namespace Yulang.I145.C696.Protocol
open Yulang.I144
open C690.Fragment (Program)
open C690.Interface (Residual Valuation Typed)
open CommonEffectRequestGeneration (Computation)

def untouched (i : Program s n) : Residual i := C690.EntryPoint.original i

def outside (i : Program s n) : Option (Residual i) :=
  if proposed i then none else some (untouched i)

theorem outside_models (i : Program s n) (excluded : ¬ ProposedF i) :
    outside i = some (untouched i) ∧
      ∀ (v : Valuation i) (out : Computation), (untouched i).Holds v out ↔ Typed i v out := by
  have no : proposed i = false := Bool.eq_false_iff.mpr excluded
  exact ⟨by simp [outside,no],C690.Rejection.deferred_models _⟩

def keep (first : Residual i) : Residual i := first

theorem keep_exact (first : Residual i) (v : Valuation i) (out : Computation) :
    (keep first).Holds v out ↔ first.Holds v out := Iff.rfl

theorem outside_actual_nested_already_has_type :
    outside C695.NestedFinite.program = some (untouched C695.NestedFinite.program) ∧
      ∃ out, (untouched C695.NestedFinite.program).Holds () out :=
  let outsideProof := outside_models C695.NestedFinite.program Controls.original_mixed_guards_are_proper.2.2.2
  ⟨outsideProof.1,let ⟨x,h⟩ := C695.NestedFinite.input_typed
    ⟨x,(outsideProof.2 () x).mpr h⟩⟩

end Yulang.I145.C696.Protocol
