import Yulang.GeneralDeclarativeI65I74OriginalWhereReport496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 DeepHead frameWhereKids400)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeDemand320 (WhereMeaning)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Delayed Ready)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open CommonNominalFullCarrier (Equivalent record)
open CommonRoleOutermostResolver (All₂)

def OriginalWhereFrame496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) (f : AuthoredBodyFrame393 p.old.state.core p.old.root) : Prop :=
  OriginalRosterCell485 p c.index (c.ordinal,f.decl) ∧ f.ordinal = c.ordinal ∧
  f.input = spanTailCapture494 c.binder a.tail ∧
  All₂ (DeepHead p.old.state.core f.input) p.old.root.demand.arguments f.decl.head ∧
  f.decl.requirements[0]? = some (tailRequirement p.old.root.demand.role c.binder c.clause) ∧
  frameWhereKids400 f = [spanWhereQuery494 p a]

theorem original_prepared_where_has_the_actual_frame496 {p : FullProblem} {t : Table}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {att : Attached p.old.state.core.current.ordinary t}
    (ready : originalPreparedWhere496 att a c) (placement : Placement) :
    ∃ f, OriginalWhereFrame496 p a c f := by
  obtain ⟨_,loc,_,raw,_⟩ := ready
  obtain ⟨_,_,_,d,cell,shape⟩ := loc
  have literal := span_frame_where_keeps_the_three_original_names494 cell shape placement
  exact ⟨spanTailFrame494 cell placement,cell,rfl,rfl,
    retained_mode_span_matches_the_actual_candidate496 raw shape,literal.1,literal.2⟩

theorem original_delayed_report_keeps_the_actual_frame496 {p : FullProblem} {t : Table}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {site : OriginalWhereDigest496}
    (att : Attached p.old.state.core.current.ordinary t) (placement : Placement)
    (checked : checkOriginalWhereReport496 p a c t (.lowerDelayed site) = true) :
    (¬ RootCycle p.old.state p.old.root) ∧ site = originalWhereDigest496 p a c ∧
      (∃ f, OriginalWhereFrame496 p a c f) ∧ Delayed (support att) (spanWhereQuery494 p a).demand := by
  obtain ⟨ready,late,eq⟩ := (check_original_where_report_exact496 att a c _).mp checked
  exact ⟨ready.1,eq,original_prepared_where_has_the_actual_frame496 ready placement,late⟩

theorem original_ready_report_keeps_the_actual_frame496 {p : FullProblem} {t : Table}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {site : OriginalWhereDigest496}
    (att : Attached p.old.state.core.current.ordinary t) (placement : Placement)
    (checked : checkOriginalWhereReport496 p a c t (.lowerReady site) = true) :
    (¬ RootCycle p.old.state p.old.root) ∧ site = originalWhereDigest496 p a c ∧
      (∃ f, OriginalWhereFrame496 p a c f) ∧ Ready (support att) (spanWhereQuery494 p a).demand := by
  obtain ⟨ready,known,eq⟩ := (check_original_where_report_exact496 att a c _).mp checked
  exact ⟨ready.1,eq,original_prepared_where_has_the_actual_frame496 ready placement,known⟩

theorem prepared_where_has_original_source_meaning_in_every_fit496 {p : FullProblem}
    {t : Table} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    {att : Attached p.old.state.core.current.ordinary t}
    (prepared : originalPreparedWhere496 att a c) (m : I72.Model) (fit : Fits p.old.state m) :
    (∀ mode, Equivalent (m.assignment (byMode a.root mode)).1
      (record a.label (.base .int) (m.assignment (byMode a.tail mode)).1)) ∧
    WhereMeaning (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot)
      (spanTailCapture494 c.binder a.tail) m.assignment a.tail (.var c.binder) :=
  retained_span_correlates_the_same_model_in_all_modes496 prepared.2.2.2.1 c.binder m fit

theorem checked_local_field_mismatch_excludes_exactly_the_reported_candidate_head496
    {p : FullProblem} {t : Table} {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {ord : Nat}
    (att : Attached p.old.state.core.current.ordinary t)
    (checked : checkOriginalWhereReport496 p a c t (.fieldMismatch ord) = true) :
    ¬RootCycle p.old.state p.old.root ∧
    ∃ d, OriginalRosterCell485 p c.index (ord,d) ∧
      ∀ (m : I72.Model), Fits p.old.state m → ∀ capture : Nat → Capture,
        ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  obtain ⟨safe,loc,conflict,rfl⟩ := (check_original_where_report_exact496 att a c _).mp checked
  exact ⟨safe,backed_conflicting_scalar_excludes_the_located_candidate496 loc att
    ((check_backed_nonint_exact496 att _).mpr conflict)⟩

theorem reported_where_availability_is_unique496 {p : FullProblem} {t : Table}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} {first second : OriginalWhereReport496}
    (left : checkOriginalWhereReport496 p a c t first = true)
    (right : checkOriginalWhereReport496 p a c t second = true) : first = second :=
  Option.some.inj ((of_decide_eq_true left).symm.trans (of_decide_eq_true right))


/-- The raw case already has the existing source-level refusal. The
new local delayed/ready findings do not receive this legacy bridge. -/
theorem raw_root_report_reconstructs_the_existing_R6_rejection496
    {p : FullProblem} {t : Table} {a : RawWhereSpan494} {c : RawTailCandidateClaim493}
    (att : Attached p.old.state.core.current.ordinary t)
    (checked : checkOriginalWhereReport496 p a c t .rawRootCycle = true) :
    ClassifiedAs p.old.state p.old.root ⟨.rejected,.rejected,[]⟩ := by
  have root := (check_original_where_report_exact496 att a c .rawRootCycle).mp checked
  exact ⟨none,.rootK2 root,.rejected,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
