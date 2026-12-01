import Yulang.GeneralDeclarativeI65I74I107PairedSourceCentreRead555

namespace Yulang.I107FixedGoals550

open GeneralNominalCenteredHeadMatExpressions (Expr value)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralDeclarativeHead320 (State Models Read read_sound)
open CommonNominalFullCarrier (Equivalent)
open GeneralNominalCommonBridge (Assignment)
open GeneralDeclarativeI65 (Fits Model)
open GeneralDeclarativeI65.I72.NestedInvariant440 (rawNominal)

def originalRawUnaryExpression555 : List Nat → Nat → Expr
  | [],binder => .variable binder
  | key::keys,binder => .nominal key [originalRawUnaryExpression555 keys binder]

theorem exact_unary_path_constructs_the_existing_original_actual_read555
    {s : State} {here last : Nat} {keys rows : List Nat}
    (raw : HasRawCentrePath555 s here keys rows last)
    (cap : Nat → Capture) (binder : Nat) (centre : (cap binder).center = last) :
    Read s cap .actual here (originalRawUnaryExpression555 keys binder) := by
  induction raw with
  | endAt here =>
    refine .capture ?_ ?_
    · change GeneralDeclarativeBounds319.Bound s.normal here (cap binder).center
      rw [centre]
      exact .refl _
    · change GeneralDeclarativeBounds319.Bound s.normal (cap binder).center here
      rw [centre]
      exact .refl _
  | @descend here key child keys j js last atRow tail ih =>
    have stored : ⟨here, .nominal key (List.ofFn (fun _ : Fin 1 => .variable child))⟩ ∈ s.equations :=
      List.mem_of_getElem? atRow
    exact .nominal (fun _ : Fin 1 => child)
      (fun _ : Fin 1 => originalRawUnaryExpression555 keys binder) stored (fun _ => ih centre)

theorem verified_raw_route_has_actual_source_semantics_under_the_original_head_model555
    {s : State} {here last : Nat} {keys rows : List Nat}
    (raw : HasRawCentrePath555 s here keys rows last)
    (cap : Nat → Capture) (binder : Nat) (centre : (cap binder).center = last)
    (m : Assignment) (fit : Models s m) :
    Equivalent (m here).1 (value (variables cap m) .actual (originalRawUnaryExpression555 keys binder)) :=
  read_sound (exact_unary_path_constructs_the_existing_original_actual_read555 raw cap binder centre) m fit

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree

theorem the_two_original_nested_roots_use_the_same_named_expression_in_every_fitting_model555
    (m : Model) (fit : Fits s m) :
    Equivalent (m.assignment asked.lower).1
      (value (variables (fun _ => gap) m.assignment) .actual (originalRawUnaryExpression555 [21,20,42] 8)) ∧
    Equivalent (m.assignment asked.upper).1
      (value (variables (fun _ => gap) m.assignment) .actual (originalRawUnaryExpression555 [21,20,42] 8)) := by
  have left : HasRawCentrePath555 raw asked.lower [21,20,42] [0,1,2] 35 :=
    (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mp (by decide +kernel)
  have right : HasRawCentrePath555 raw asked.upper [21,20,42] [3,4,5] 35 :=
    (the_raw_centre_path_accepts_exactly_its_written_child_and_cannot_skip_a_position555 _ _ _ _ _).mp (by decide +kernel)
  exact ⟨verified_raw_route_has_actual_source_semantics_under_the_original_head_model555 left (fun _ => gap) 8 rfl
      m.assignment fit.1.1,
    verified_raw_route_has_actual_source_semantics_under_the_original_head_model555 right (fun _ => gap) 8 rfl
      m.assignment fit.1.1⟩

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
