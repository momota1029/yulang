import Yulang.GeneralDeclarativeI65I74I107OriginalCentreWitness554

namespace Yulang.I107FixedGoals550

open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Binding ValueBind DeepRead DeepArgument DeepArguments Fits Model)
open GeneralDeclarativeWhere319 (Capture)
open PresenceNormalForm (Atom)

def AreOriginalValueLeaves555 (s : State) (cap : Nat → Capture) (xs : List Binding) : Prop :=
  ∀ n l u, Binding.value n l u ∈ xs → ValueBind s (cap n) l u

private theorem join_original_value_leaves555 {s cap before after}
    (left : AreOriginalValueLeaves555 s cap before) (right : AreOriginalValueLeaves555 s cap after) :
    AreOriginalValueLeaves555 s cap (before ++ after) := by
  intro n l u mem
  rcases List.mem_append.mp mem with h|h
  · exact left n l u h
  · exact right n l u h

theorem original_deep_read_attests_every_value_leaf555 {s cap context pat a b xs}
    (read : DeepRead s cap context pat a b xs) : AreOriginalValueLeaves555 s cap xs := by
  refine DeepRead.rec (motive_1 := fun _ _ _ _ bs _ => AreOriginalValueLeaves555 s cap bs)
    (motive_2 := fun _ _ _ _ _ bs _ => AreOriginalValueLeaves555 s cap bs)
    (motive_3 := fun _ _ _ _ _ bs _ => AreOriginalValueLeaves555 s cap bs)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ read
  · intro name lo hi ctx stored n l u mem
    cases List.mem_singleton.mp mem
    exact stored
  · intro ctx before after found key ps par use modes table row ih
    exact ih
  · intro ctx n l u mem; cases mem
  · intro ctx par pat a b current pars pats as bs later head tail ih rest
    exact join_original_value_leaves555 ih rest
  · intro ctx pat a b found inner ih; exact ih
  · intro ctx pat b a found inner ih; exact ih
  · intro ctx pat before after a b x y ih1 ih2
    exact join_original_value_leaves555 ih1 ih2
  · intro pat ctx a b unused n l u mem; cases mem
  · intro key ctx a b row n l u mem; cases List.mem_singleton.mp mem
  · intro key ctx a b row n l u mem; cases List.mem_singleton.mp mem
  · intro key ctx a b left right n l u mem
    rcases List.mem_cons.mp mem with h|h
    · cases h
    · cases List.mem_singleton.mp h
  · intro pat ctx a b unused n l u mem; cases mem

def HasWrittenCentreBounds555 (s : State) (cap : Capture) : Prop :=
  (Atom.tyLe (.var cap.lower) (.var cap.center)) ∈ s.current.ordinary.normal.ordinary ∧
  (Atom.tyLe (.var cap.center) (.var cap.upper)) ∈ s.current.ordinary.normal.ordinary

theorem the_recorded_binder_centre_fits_the_actual_leaf_when_its_written_bounds_are_present555
    {s : State} {b : Capture} {l u : TyTerm Nat}
    (leaf : ValueBind s b l u) (edges : HasWrittenCentreBounds555 s b)
    (m : Model) (mfit : Fits s m) :
    OccupiesOrdinarySpan552 m.assignment l u (.var b.center) := by
  have ordinary := mfit.1.1.1.1
  exact ⟨CommonNominalFullCarrier.subtype_trans
    (ordinary _ leaf.lowToSlot) (ordinary _ edges.1),
    CommonNominalFullCarrier.subtype_trans
    (ordinary _ edges.2) (ordinary _ leaf.slotToHigh)⟩

theorem actual_deep_value_leaves_all_use_the_recorded_centre_of_their_binder555
    {s : State} {cap : Nat → Capture} {context pat a b xs}
    (read : DeepRead s cap context pat a b xs)
    (written : ∀ n l u, Binding.value n l u ∈ xs → HasWrittenCentreBounds555 s (cap n))
    (m : Model) (fit : Fits s m) :
    ∀ n l u, Binding.value n l u ∈ xs →
      OccupiesOrdinarySpan552 m.assignment l u (.var (cap n).center) := by
  intro n l u mem
  exact the_recorded_binder_centre_fits_the_actual_leaf_when_its_written_bounds_are_present555
    (original_deep_read_attests_every_value_leaf555 read n l u mem) (written n l u mem) m fit

end Yulang.I107FixedGoals550
