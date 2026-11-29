import Yulang.GeneralDeclarativeI65I74G06Goal498
import Yulang.GeneralDeclarativeI65I74OriginalWhereReport496

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction Supported)
open GeneralDeclarativeLowerKnown321 (Alias Knows alias_mono knows_mono)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeDemand320 (where_args)
open OpenTail414 (checkProjectedConstructor496 check_projected_constructor_exact496
  checkRawDemandCycle496 check_raw_K2_is_original_RootCycle496)
open RetainedFull445 (FullProblem)

theorem g06_available_equations_agree_with_independent_support498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    (exact : G06SupportExact498 source t) (attached : Attached p.old.state.core.current.ordinary t)
    (row : Equation) :
    row ∈ (restriction (support attached)).equations ↔ row ∈ (restriction source).equations :=
  (visible_iff attached row).trans (exact.2.2 row)

theorem g06_known_constructor_uses_the_independent_support498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    (exact : G06SupportExact498 source t) (attached : Attached p.old.state.core.current.ordinary t)
    (site : Nat) (tag : GeneralDeclarativeLowerKnown321.Tag) :
    Knows (restriction (support attached)) site tag ↔ Knows (restriction source) site tag :=
  ⟨fun known => knows_mono (s := restriction (support attached)) (t := restriction source) rfl
      (fun row => (g06_available_equations_agree_with_independent_support498 exact attached row).mp) known,
    fun known => knows_mono (s := restriction source) (t := restriction (support attached)) rfl
      (fun row => (g06_available_equations_agree_with_independent_support498 exact attached row).mpr) known⟩

theorem g06_positive_lower_test_is_exact_for_independent_support498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    (exact : G06SupportExact498 source t) (site : Nat) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary t site = true ↔
      ∃ tag, Knows (restriction source) site tag := by
  obtain ⟨attached⟩ := exact.1
  rw [check_projected_constructor_exact496 attached]
  exact exists_congr (g06_known_constructor_uses_the_independent_support498 exact attached site)

theorem g06_negative_lower_test_is_exact_for_independent_support498
    {p : FullProblem} {t : Table} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    (exact : G06SupportExact498 source t) (site : Nat) :
    checkProjectedConstructor496 p.old.state.core.current.ordinary t site = false ↔
      ∀ tag, ¬ Knows (restriction source) site tag := by
  constructor
  · intro no tag this
    have yes := (g06_positive_lower_test_is_exact_for_independent_support498 exact site).mpr ⟨tag,this⟩
    rw [no] at yes
    contradiction
  · intro unknown
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨tag,this⟩ := (g06_positive_lower_test_is_exact_for_independent_support498 exact site).mp yes
    exact unknown tag this

theorem g06_real_frame_preserves_all_where_arguments_in_one_model498
    {p : FullProblem} {a : G06OriginalSite498 p}
    (correlated : G06CorrelatedRead498 a) (m : I72.Model) (fit : Fits p.old.state m) :
    G06SameFrameEvidence498 m a :=
  where_args correlated.2.2 m.assignment fit.1.1

theorem g06_independent_meaning_reflects_the_actual_frame_or_failed_head498
    {p : FullProblem} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    {allowed : G06FrameAuthority498 p} {known : G06ConflictKey498 → Prop}
    {checkConflict : G06ReadConflict498} (conflicts : G06ConflictInputExact498 source checkConflict known)
    (report : G06Report498) (independent : G06LocalMeaning498 source allowed known report)
    (m : I72.Model) (fit : Fits p.old.state m) :
    G06OriginalModelEvidence498 m allowed report := by
  cases report with
  | rawRoot => exact independent
  | positiveMismatch key =>
    obtain ⟨d,_,_,actual,_,_,_,_,_,_,_,no⟩ := conflicts.2 key independent.2
    exact ⟨d,actual,no m fit⟩
  | delayed _ =>
    obtain ⟨_,a,permission,itsKey,correlated,_⟩ := independent
    exact ⟨a,permission,itsKey,correlated,g06_real_frame_preserves_all_where_arguments_in_one_model498 correlated m fit⟩
  | ready _ =>
    obtain ⟨_,a,permission,itsKey,correlated,_⟩ := independent
    exact ⟨a,permission,itsKey,correlated,g06_real_frame_preserves_all_where_arguments_in_one_model498 correlated m fit⟩

def checkG06ActualRawRoot498 (p : FullProblem) : Bool :=
  checkRawDemandCycle496 p.old.state.core.current.ordinary p.old.root.demand

theorem g06_raw_root_test_does_not_need_a_support_table498 (p : FullProblem) :
    checkG06ActualRawRoot498 p = true ↔ RootCycle p.old.state p.old.root :=
  check_raw_K2_is_original_RootCycle496 p

theorem g06_known_delayed_ready_and_mismatch_cannot_hide_real_raw_root498
    {p : FullProblem} {completed : Nat → Prop}
    {source : Supported p.old.state.core.current.ordinary completed}
    (allowed : G06FrameAuthority498 p) (known : G06ConflictKey498 → Prop) (root : RootCycle p.old.state p.old.root)
    (report : G06Report498) (notRaw : report ≠ .rawRoot) :
    ¬ G06LocalMeaning498 source allowed known report := by
  cases report with
  | rawRoot => exact False.elim (notRaw rfl)
  | positiveMismatch _ | delayed _ | ready _ => exact fun other => other.1 root

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
