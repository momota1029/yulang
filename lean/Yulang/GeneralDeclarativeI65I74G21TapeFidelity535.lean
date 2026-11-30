import Yulang.GeneralDeclarativeI65I74G21TwoOriginalArguments535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

private theorem site_ext {a b : Site} (i : a.ordinal = b.ordinal)
    (v : a.parameter = b.parameter) : a = b := by
  cases a; cases b; cases i; cases v; rfl

theorem same_known_constructor_and_native_inputs_have_a_unique_kind_tape
    {e table key arity l r} {a b : List Site}
    (ha : checkTape e table key arity l r a = true)
    (hb : checkTape e table key arity l r b = true) : a = b := by
  have aa := (check_tape_exact.mp ha).2.2.2
  have bb := (check_tape_exact.mp hb).2.2.2
  have ord := aa.1.trans bb.1.symm
  apply List.ext_getElem?
  intro i
  have same := congrArg (fun xs : List Nat => xs[i]?) ord
  simp only [List.getElem?_map] at same
  cases x : a[i]? <;> cases y : b[i]? <;> simp only [x,y,Option.map_none,Option.map_some] at same
  · rfl
  · cases same
  · cases same
  · rename_i u v
    have i := Option.some.inj same
    have vu := two_accepted_claims_at_the_same_ordinal_have_the_same_parameter i
      (aa.2 u (List.mem_of_getElem? x)) (bb.2 v (List.mem_of_getElem? y))
    exact congrArg some (site_ext i vu)

theorem repeated_original_read_agrees_on_both_physical_terms_in_any_fitting_model
    {s q w z} (a : OriginalKindInput s q w) (b : OriginalKindInput s q z)
    (argument : w.argumentOrdinal = z.argumentOrdinal)
    (m : GeneralDeclarativeI65.Model) (fit : GeneralDeclarativeI65.Fits s m) :
    a.left.endpoint = b.left.endpoint ∧ a.right.endpoint = b.right.endpoint := by
  have argA := a.requestAt
  rw [argument] at argA
  have same := Option.some.inj (argA.symm.trans b.requestAt)
  obtain ⟨leftA,rightA⟩ := original_kind_input_reads_both_native_sides_in_every_model a m fit
  obtain ⟨leftB,rightB⟩ := original_kind_input_reads_both_native_sides_in_every_model b m fit
  rw [same] at leftA rightA
  exact ⟨Option.some.inj (leftA.symm.trans leftB),Option.some.inj (rightA.symm.trans rightB)⟩

end Yulang.G21OriginalKind535
