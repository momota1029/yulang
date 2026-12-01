import Yulang.GeneralDeclarativeI65I74G20EndpointTape534

set_option backward.isDefEq.respectTransparency false

namespace Yulang.G20OriginalEnd534
open GeneralDeclarativeI65
open GeneralDeclarativeI65.I72.NestedInvariant440
open CommonDeclaredNominalInspection (Registry Parameter)
open CommonRecursiveNominalIntervals (ContextWellFormed)
open CommonNominalFullCarrier (Subtype)
open GeneralDeclarativeWitnessFullIntervals357 (ContextDerives)
open PresenceNormalForm (Atom)

/-- Four original row ordinals, independently of the modeling assignment.
A diagonal may share an ordinal only when the rows actually coincide. -/
structure CrossingRows where
  ab : Nat
  ad : Nat
  cb : Nat
  cd : Nat
  deriving DecidableEq

def inequality (a b : Nat) : Atom Nat := .tyLe (.var a) (.var b)

def ExactCrossingRows (s : State) (a b c d : Nat) (w : CrossingRows) : Prop :=
  let rows := s.current.ordinary.normal.ordinary
  rows[w.ab]? = some (inequality a b) ∧
  rows[w.ad]? = some (inequality a d) ∧
  rows[w.cb]? = some (inequality c b) ∧
  rows[w.cd]? = some (inequality c d)

def checkCrossingRows (s : State) (a b c d : Nat) (w : CrossingRows) : Bool :=
  have : Decidable (ExactCrossingRows s a b c d w) := by unfold ExactCrossingRows; infer_instance
  decide (ExactCrossingRows s a b c d w)

theorem exact_crossing_rows_iff {s a b c d w} :
    checkCrossingRows s a b c d w = true ↔ ExactCrossingRows s a b c d w := by
  simp [checkCrossingRows]

private theorem actualRowSound {s : State} {a b idx : Nat} (m : Model) (fit : Fits s m)
    (used : s.current.ordinary.normal.ordinary[idx]? = some (inequality a b)) :
    Subtype (m.assignment a).1 (m.assignment b).1 := by
  exact fit.1.1.1.1 _ (List.mem_of_getElem? used)

theorem fitted_crossing_receipt_means_all_four_inequalities {s a b c d w}
    (rows : checkCrossingRows s a b c d w = true) (m : Model) (fit : Fits s m) :
    Subtype (m.assignment a).1 (m.assignment b).1 ∧
    Subtype (m.assignment a).1 (m.assignment d).1 ∧
    Subtype (m.assignment c).1 (m.assignment b).1 ∧
    Subtype (m.assignment c).1 (m.assignment d).1 := by
  obtain ⟨ab,ad,cb,cd⟩ := exact_crossing_rows_iff.mp rows
  exact ⟨actualRowSound m fit ab,actualRowSound m fit ad,
    actualRowSound m fit cb,actualRowSound m fit cd⟩

theorem fitted_explicit_rows_validate_comparison_at_any_existing_used_depth
    {s a b c d w} (rows : checkCrossingRows s a b c d w = true)
    {keys : List Nat} (authors : UnaryUsedModes s.modes keys)
    {outer inner : Nat} {p : Parameter} (outerMode : s.modes[outer]? = some [inv])
    (innerMode : s.modes[inner]? = some [p]) (used : validInner p)
    (m : Model) (fit : Fits s m) :
    let left := pointWrap outer (wrapMany keys (nestedInner inner a b))
    let right := pointWrap outer (wrapMany keys (nestedInner inner c d))
    ContextWellFormed s.modes false left ∧ ContextWellFormed s.modes false right ∧
      ContextDerives s.modes m.assignment false left right :=
  (arbitrary_used_nominal_prefix_semantic_four_crossings440 authors outerMode innerMode used
    a b c d m.assignment).mpr (fitted_crossing_receipt_means_all_four_inequalities rows m fit)

theorem missing_exact_left_to_right_crossing_cannot_pass {s a b c d w}
    (missing : s.current.ordinary.normal.ordinary[w.ad]? ≠ some (inequality a d)) :
    checkCrossingRows s a b c d w = false := by
  cases confirmed : checkCrossingRows s a b c d w with
  | false => rfl
  | true => exact (missing (exact_crossing_rows_iff.mp confirmed).2.1).elim

theorem missing_exact_right_to_left_crossing_cannot_pass {s a b c d w}
    (missing : s.current.ordinary.normal.ordinary[w.cb]? ≠ some (inequality c b)) :
    checkCrossingRows s a b c d w = false := by
  cases confirmed : checkCrossingRows s a b c d w with
  | false => rfl
  | true => exact (missing (exact_crossing_rows_iff.mp confirmed).2.2.1).elim

end Yulang.G20OriginalEnd534
