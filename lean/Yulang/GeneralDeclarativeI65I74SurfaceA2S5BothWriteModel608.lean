import Yulang.GeneralDeclarativeI65I74SurfaceA2S5LeafWrite607

/-! Two fresh original literal reservations, no third where row.
The second overwrite preserves the earlier committed row. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
open SurfaceA2Goal594 S1 S1.File596 S4 S5
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (nominal Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl)

def appendParentLiteral (s : Scheme) (child result parent value : Nat) :
    GeneralDeclarativeHead320.State :=
  { appendLiteral s child result with
    equations := (appendLiteral s child result).equations ++ [literalRow parent value] }

def postBoth (m : Assignment) (child result parent value : Nat) : Assignment :=
  overwriteLiteral (overwriteLiteral m child result) parent value

theorem the_second_fresh_literal_preserves_the_first_and_fits_the_complete_graph
    {f : File} {q : Nat} {c : Call} {s : Scheme} {m : Assignment}
    {child result parent value : Nat}
    (ex : S2.ExactPrefix f q c s.originalPrefix)
    (first : GeneralDeclarativeHead320.Models (appendLiteral s child result)
      (overwriteLiteral m child result))
    (secondFresh : notOldInputSlot f q parent)
    (distinct : parent ≠ child) :
    GeneralDeclarativeHead320.Models (appendParentLiteral s child result parent value)
      (postBoth m child result parent value) := by
  have base : GeneralDeclarativeHead320.Models (raw s) (overwriteLiteral m child result) :=
    ⟨first.1,fun e mem => first.2 e (List.mem_append_left _ mem)⟩
  have laterFit := literal_overwrite_models_the_actual_appended_graph ex base secondFresh (ctor := value)
  refine ⟨laterFit.1,?_⟩
  intro e h
  change e ∈ ((raw s).equations ++ [literalRow child result]) ++ [literalRow parent value] at h
  rcases List.mem_append.mp h with early | second
  · rcases List.mem_append.mp early with oldMem | firstRow
    · exact laterFit.2 e (List.mem_append_left _ oldMem)
    · rw [List.mem_singleton] at firstRow
      subst e
      change Equivalent (postBoth m child result parent value child).1 (nominal result [])
      have other := (literal_overwrite_keeps_every_other_input_and_all_rows
        (overwriteLiteral m child result) parent value child (Ne.symm distinct)).1
      unfold postBoth
      rw [other]
      have actual : (overwriteLiteral m child result child).1 = nominal result [] := by
        simp [overwriteLiteral] <;> rfl
      rw [actual]
      exact eqv_refl _
  · exact laterFit.2 e (List.mem_append_right _ second)

theorem two_real_literals_are_read_at_their_consecutive_original_addresses (s : Scheme)
    (child result parent value : Nat) :
    (appendParentLiteral s child result parent value).equations[(raw s).equations.length]? =
      some (literalRow child result) ∧
    (appendParentLiteral s child result parent value).equations[(raw s).equations.length+1]? =
      some (literalRow parent value) := by
  constructor
  · change (((raw s).equations ++ [literalRow child result]) ++
      [literalRow parent value])[(raw s).equations.length]? = _
    rw [List.getElem?_append_left (by simp)]
    exact appended_literal_is_read_at_the_actual_last_raw_address s child result
  · change (((raw s).equations ++ [literalRow child result]) ++
      [literalRow parent value])[(raw s).equations.length+1]? = _
    rw [List.getElem?_append_right (by simp)]
    simp

theorem the_second_literal_read_is_from_the_same_model_as_the_first (m : Assignment)
    {child result parent value : Nat} (distinct : parent ≠ child) :
    readNullary (postBoth m child result parent value child).1 = some result ∧
    readNullary (postBoth m child result parent value parent).1 = some value := by
  simp [postBoth,overwriteLiteral,distinct.symm,readNullary,nominal]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5.Inspect.PostOutput
