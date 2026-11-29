import Yulang.GeneralDeclarativeI65I74G06FixedGoal500
import Yulang.GeneralDeclarativeI65I74G06OriginalLowerChange498

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeOrigins321 (Supported restriction)
open GeneralDeclarativeLowerKnown321 (Knows)
open GeneralDeclarativeWitnessOrigins350 (Table)

/-- Equal report keys commit to all three names at the original where
position, even across different problem indices. It does not follow that
the sites, their models or their availability statuses agree. -/
theorem g06_equal_report_keys_have_the_same_complete_where_capture501
    {p q : FullProblem} {a : G06OriginalSite498 p} {b : G06OriginalSite498 q}
    (same : a.key = b.key) : captureKey498 a.argument = captureKey498 b.argument := by
  have x := g06_where_key_keeps_the_actual_argument_capture498 a
  have y := g06_where_key_keeps_the_actual_argument_capture498 b
  rw [same,y] at x
  exact (Option.some.inj x).symm

theorem g06_actual_correlated_nonraw_site_has_one_availability_status501
    {p : FullProblem} {done : Nat → Prop}
    (source : Supported p.old.state.core.current.ordinary done)
    (allow : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop)
    (a : G06OriginalSite498 p) (safe : ¬ RootCycle p.old.state p.old.root)
    (allowed : allow a) (correlated : G06CorrelatedRead498 a) :
    (G06LocalMeaning498 source allow known (.ready a.key) ∨
      G06LocalMeaning498 source allow known (.delayed a.key)) ∧
    ¬ (G06LocalMeaning498 source allow known (.ready a.key) ∧
      G06LocalMeaning498 source allow known (.delayed a.key)) := by
  classical
  refine ⟨?_,fun both => the_same_g06_marker_cannot_cover_both_unknown_and_known_lower498 a.key both.2 both.1⟩
  by_cases yes : ∃ tag, Knows (restriction source) a.argument.lower tag
  · exact Or.inl ⟨safe,a,allowed,rfl,correlated,yes⟩
  · exact Or.inr ⟨safe,a,allowed,rfl,correlated,fun tag k => yes ⟨tag,k⟩⟩

theorem g06_exact_inputs_never_accept_both_availability_reports_at_one_key501
    {p : FullProblem} {t : Table} {done : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary done} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (positive : G06ConflictInputExact498 source conflict known)
    (key : G06SiteKey498) (ready delayed : G06FiniteWitness498) :
    ¬ (checkG06ConcreteEnvelope499 p t frame conflict (.inr (.ready key)) (.inr ready) = true ∧
       checkG06ConcreteEnvelope499 p t frame conflict (.inr (.delayed key)) (.inr delayed) = true) := by
  rintro ⟨yes,no⟩
  exact the_same_g06_marker_cannot_cover_both_unknown_and_known_lower498 key
    ((concrete_g06_local_entry_has_exact_original_wire_iff499 support authority positive _).mp ⟨delayed,no⟩)
    ((concrete_g06_local_entry_has_exact_original_wire_iff499 support authority positive _).mp ⟨ready,yes⟩)

theorem g06_exact_inputs_accept_one_availability_report_for_a_correlated_site501
    {p : FullProblem} {t : Table} {done : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary done} (support : G06SupportExact498 source t)
    {frame : G06ReadFrame498 p} {allow : G06FrameAuthority498 p}
    (authority : G06FrameInputExact498 frame allow)
    {conflict : G06ReadConflict498} {known : G06ConflictKey498 → Prop}
    (positive : G06ConflictInputExact498 source conflict known)
    (a : G06OriginalSite498 p) (safe : ¬ RootCycle p.old.state p.old.root)
    (allowed : allow a) (correlated : G06CorrelatedRead498 a) :
    (∃ w, checkG06ConcreteEnvelope499 p t frame conflict (.inr (.ready a.key)) (.inr w) = true) ∨
    (∃ w, checkG06ConcreteEnvelope499 p t frame conflict (.inr (.delayed a.key)) (.inr w) = true) := by
  have meaning := g06_actual_correlated_nonraw_site_has_one_availability_status501
    source allow known a safe allowed correlated
  rcases meaning.1 with yes | no
  · exact .inl ((concrete_g06_local_entry_has_exact_original_wire_iff499 support authority positive _).mpr yes)
  · exact .inr ((concrete_g06_local_entry_has_exact_original_wire_iff499 support authority positive _).mpr no)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
