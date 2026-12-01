import Yulang.GeneralDeclarativeI65I74G21OrderedGroundTable537
import Yulang.GeneralDeclarativeI65I74FiniteObservationQuotient471

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleRegularGraph (Graph Node successors)
open FiniteWorklist (Path)
open CommonRoleGraphBisimulation (observe ObservationallyEqual)
open Yulang.QuotientObservation471 (ReturnsUpToEquality Wire replay)

def groundColorCode537 : GroundColor537 → Nat
  | .emptyEffect => 0
  | .valueBase .int => 1
  | .valueBase .str => 2
  | .valueBase .bool => 3
  | .valueBase .unit => 4

theorem ground_color_codes_are_injective537 {first last : GroundColor537}
    (eq : groundColorCode537 first = groundColorCode537 last) : first = last := by
  cases first with
  | emptyEffect =>
    cases last with
    | emptyEffect => rfl
    | valueBase b => cases b <;> cases eq
  | valueBase a =>
    cases last with
    | emptyEffect => cases a <;> cases eq
    | valueBase b => cases a <;> cases b <;> cases eq <;> rfl

/-- The closed, one-layer structural view of an already grounded
descriptor. It neither unfolds nominal bodies nor treats unresolved
ordinary or effect vertices as grounded. -/
def groundStar537 (key : Nat) (colors : List GroundColor537) : Graph (colors.length+1) :=
  Fin.cases (.nominal key (List.ofFn fun j : Fin colors.length => j.succ))
    (fun j => .scalar (groundColorCode537 colors[j]))

theorem ground_star_root_has_all_children_in_original_order537 (key : Nat) (colors : List GroundColor537) :
    groundStar537 key colors 0 = .nominal key (List.ofFn fun j : Fin colors.length => j.succ) := rfl

theorem ground_star_child_reads_its_own_typed_color537 (key : Nat) {colors : List GroundColor537}
    (j : Fin colors.length) :
    groundStar537 key colors j.succ = .scalar (groundColorCode537 colors[j]) := by
  simp [groundStar537]

theorem ground_star_is_closed537 {key colors} (i : Fin (colors.length + 1)) :
    groundStar537 key colors i ≠ .unresolved := by
  refine Fin.cases ?_ (fun _ => ?_) i
  · rw [ground_star_root_has_all_children_in_original_order537]
    intro e
    cases e
  · rw [ground_star_child_reads_its_own_typed_color537]
    intro e
    cases e

theorem same_grounded_color_is_exactly_the_same_child_observation537
    (key : Nat) {cs : List GroundColor537} (i j : Fin cs.length) :
    ObservationallyEqual (groundStar537 key cs) i.succ j.succ ↔ cs[i] = cs[j] := by
  constructor
  · intro eq
    have here := eq 1
    simp only [observe,ground_star_child_reads_its_own_typed_color537] at here
    exact ground_color_codes_are_injective537 (CommonRoleGraphBisimulation.View.scalar.inj here)
  · intro same depth
    cases depth with
    | zero => rfl
    | succ n =>
      simp [observe,ground_star_child_reads_its_own_typed_color537,same]

private theorem no_forward_motion_from_a_ground_leaf537
    (key : Nat) {cs : List GroundColor537} (j : Fin cs.length)
    {finish : Fin (cs.length+1)}
    (steps : Path (successors (groundStar537 key cs)) j.succ finish) : finish = j.succ := by
  cases steps with
  | nil => rfl
  | cons e rest =>
    simp [successors,ground_star_child_reads_its_own_typed_color537] at e

theorem no_returns_in_the_grounded_one_layer_structural_view537 {key cs}
    (i : Fin (cs.length+1)) : ¬ ReturnsUpToEquality (groundStar537 key cs) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rintro ⟨child,first,finish,steps,eq⟩
    have member : child ∈ List.ofFn (fun j : Fin cs.length => j.succ) := by
      simpa [successors,ground_star_root_has_all_children_in_original_order537] using first
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
    have atLeaf := no_forward_motion_from_a_ground_leaf537 key j steps
    subst finish
    have different := eq 1
    simp [observe,ground_star_child_reads_its_own_typed_color537,
      ground_star_root_has_all_children_in_original_order537] at different
  · rintro ⟨_,first,_,_,_⟩
    simp [successors,ground_star_child_reads_its_own_typed_color537] at first

theorem finite_quotient_replay_exists_for_the_closed_grounded_structural_view537 {key cs}
    (i : Fin (cs.length+1)) :
    (∃ (k : Nat) (w : Wire (cs.length+1) k), replay (groundStar537 key cs) i w = some false) ∧
    ¬ (∃ (k : Nat) (w : Wire (cs.length+1) k), replay (groundStar537 key cs) i w = some true) := by
  have rx := Yulang.QuotientObservation471.exists_exact_finite_replay (ground_star_is_closed537 (key:=key)) i
  have no := no_returns_in_the_grounded_one_layer_structural_view537 (key:=key) i
  exact ⟨rx.2.mpr no,fun h => no (rx.1.mp h)⟩

end Yulang.G21OriginalKind535
