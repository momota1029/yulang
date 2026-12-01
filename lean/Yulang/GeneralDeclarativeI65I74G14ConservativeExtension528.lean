import Yulang.GeneralDeclarativeI65I74G14SameModel528

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open RetainedFull445 (FullProblem)
open CommonNominalFullCarrier (Ty Equivalent)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)

theorem compatible_projection_batches_conjoin_without_overwriting_any_previous_row528
    (p : FullProblem) (a b : List ProjectionWire528) (m : Model) :
    FitsWithProjections528 p (a ++ b) m ↔
      FitsWithProjections528 p a m ∧ FitsWithProjections528 p b m := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun w hw => h.2 w (List.mem_append_left _ hw)⟩,
      ⟨h.1,fun w hw => h.2 w (List.mem_append_right _ hw)⟩⟩
  · rintro ⟨left,right⟩
    exact ⟨left.1,fun w hw => (List.mem_append.mp hw).elim (left.2 w) (right.2 w)⟩

theorem distinct_physical_output_rows_sharing_one_target_require_equivalence_not_priority528
    (p : FullProblem) {rows : List ProjectionWire528} (m : Model)
    (fit : FitsWithProjections528 p rows m) {a b : ProjectionWire528}
    (left : a ∈ rows) (right : b ∈ rows) (same : a.target = b.target) {v u : Ty}
    (readA : readActualProjection528 a m = some v) (readB : readActualProjection528 b m = some u) :
    Equivalent v u := by
  obtain ⟨x,actualX,first⟩ := fit.2 a left
  obtain ⟨y,actualY,second⟩ := fit.2 b right
  have vx : v = x := Option.some.inj (readA.symm.trans actualX)
  have uy : u = y := Option.some.inj (readB.symm.trans actualY)
  subst x
  subst y
  rw [same] at first
  exact eqv_trans ⟨first.2,first.1⟩ second

theorem adding_a_valid_projection_tape_cannot_drop_an_existing_B6_retained_constraint528
    (p : FullProblem) (rows : List ProjectionWire528) (m : Model)
    (fit : FitsWithProjections528 p rows m)
    (old : RetainedEquation p.state.base) (already : old ∈ p.state.retained) :
    old.Means m :=
  fit.1.2 old already

theorem projection_rows_already_true_in_every_old_model_preserve_all_old_models528
    (p : FullProblem) (rows : List ProjectionWire528)
    (kept : ∀ w ∈ rows, ∀ m, FitsFull p.state m → RetainedProjectionMeans528 w m) :
    ∀ m, FitsWithProjections528 p rows m ↔ FitsFull p.state m :=
  fun m => ⟨And.left,fun fit => ⟨fit,fun w hw => kept w hw m fit⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
