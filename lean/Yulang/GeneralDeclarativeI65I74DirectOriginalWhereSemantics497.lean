import Yulang.GeneralDeclarativeI65I74DirectOriginalWhereCheck497
import Yulang.GeneralDeclarativeI65I74OriginalInventoryConsistency497

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (AuthoredBodyFrame393 DeepHead frameWhereKids400)
open GeneralDeclarativeEmissionForest322 (Placement)
open GeneralDeclarativeDemand320 (WhereMeaning)
open GeneralDeclarativeHead320 (byMode)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Delayed Ready)
open CommonNominalFullCarrier (Equivalent record)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarations (Declaration)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)

def DirectWhereAvailabilityMeaning497 {p : FullProblem} {t : Table}
    (att : Attached p.old.state.core.current.ordinary t) (r : OriginalAvailabilityReceipt497) : Prop :=
  match r.availability with
  | .delayed => Delayed (support att) (spanWhereQuery494 p r.span).demand
  | .ready => Ready (support att) (spanWhereQuery494 p r.span).demand

theorem accepted_direct_availability_retains_its_source_frame_and_every_fitting_model497
    {p : FullProblem} {t : Table} {w : OriginalAvailabilityWire497}
    (placement : Placement) (checked : checkDirectOriginalWhereWire497 p t (.availability w) = true) :
    ∃ (att : Attached p.old.state.core.current.ordinary t) (r : OriginalAvailabilityReceipt497)
      (f : AuthoredBodyFrame393 p.old.state.core p.old.root),
      r.wire = w ∧ OriginalRosterCell485 p w.index (w.whereDigest.ordinal,f.decl) ∧
      OriginalWhereFrame496 p r.span r.claim f ∧
      r.digest = originalWhereDigest496 p r.span r.claim ∧
      DirectWhereAvailabilityMeaning497 att r ∧
      (∀ m : I72.Model, Fits p.old.state m →
        (∀ mode, Equivalent (m.assignment (byMode r.span.root mode)).1
          (record r.span.label (.base .int) (m.assignment (byMode r.span.tail mode)).1)) ∧
        WhereMeaning (authoredRegistry p.old.state.core.current).constructors
          (interpretation p.old.state.core.current.environment.source.snapshot)
          f.input m.assignment r.span.tail (.var r.claim.binder)) := by
  obtain ⟨att,r,rel,wire⟩ := (direct_original_where_check_iff_independent_meaning497 ..).mp checked
  have unfoldRel : originalPreparedWhere496 att r.span r.claim ∧
      DirectWhereAvailabilityMeaning497 att r ∧
      r.digest = originalWhereDigest496 p r.span r.claim := by
    rcases r with ⟨a,c,status,site⟩
    cases status <;> exact rel.2.2
  obtain ⟨f,frame,atI⟩ := original_availability_keeps_a_matching_head_at_its_own_cell497 att rel placement
  have exactOrdinal : r.claim.ordinal = w.whereDigest.ordinal := by
    have digestEq : r.digest = w.whereDigest := congrArg OriginalAvailabilityWire497.whereDigest wire
    exact congrArg OriginalWhereDigest496.ordinal (unfoldRel.2.2.symm.trans digestEq)
  refine ⟨att,r,f,wire,exactOrdinal ▸ atI,frame,unfoldRel.2.2,unfoldRel.2.1,fun m fit => ?_⟩
  simpa only [frame.2.2.1] using
    prepared_where_has_original_source_meaning_in_every_fit496 unfoldRel.1 m fit

theorem accepted_direct_typed_mismatch_refutes_its_own_authored_head497
    {p : FullProblem} {t : Table} {w : OriginalCenterConflictWire497}
    (checked : checkDirectOriginalWhereWire497 p t (.mismatch w) = true) :
    ¬RootCycle p.old.state p.old.root ∧
    ∃ d : Declaration, OriginalRosterCell485 p w.index (w.ordinal,d) ∧
      ∀ m : I72.Model, Fits p.old.state m → ∀ capture,
        ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  obtain ⟨safe,att,r,rel,eq⟩ := (direct_original_where_check_iff_independent_meaning497 ..).mp checked
  obtain ⟨d,cell,no⟩ := original_center_conflict_really_excludes_its_own_declaration497 att
    ((original_center_conflicts_at_its_real_cell_are_exact497 att w.index r).mpr rel)
  have exactOrdinal : r.candidate.ordinal = w.ordinal := congrArg OriginalCenterConflictWire497.ordinal eq
  exact ⟨safe,d,exactOrdinal ▸ cell,no⟩

theorem actual_direct_local_read_and_mismatch_cannot_share_a_fitting_cell497
    {p : FullProblem} {t : Table} {w : OriginalAvailabilityWire497} {x : OriginalCenterConflictWire497}
    (placement : Placement) (m : I72.Model) (fits : Fits p.old.state m) (sameCell : w.index = x.index)
    (positive : checkDirectOriginalWhereWire497 p t (.availability w) = true) :
    checkDirectOriginalWhereWire497 p t (.mismatch x) = false := by
  apply Bool.eq_false_iff.mpr
  intro mismatch
  obtain ⟨_,_,f,_,actually,frame,_,_,_⟩ :=
    accepted_direct_availability_retains_its_source_frame_and_every_fitting_model497 placement positive
  obtain ⟨_,d,opposite,never⟩ := accepted_direct_typed_mismatch_refutes_its_own_authored_head497 mismatch
  rw [sameCell] at actually
  have eq : f.decl = d := Option.some.inj (actually.1.symm.trans opposite.1)
  exact never m fits f.input (eq ▸ frame.2.2.2.1)

theorem direct_checked_raw_root_reconstructs_the_existing_rejection497
    {p : FullProblem} {t : Table}
    (checked : checkDirectOriginalWhereWire497 p t .rawRootCycle = true) :
    ClassifiedAs p.old.state p.old.root ⟨.rejected,.rejected,[]⟩ :=
  ⟨none,.rootK2 ((direct_original_where_check_iff_independent_meaning497 ..).mp checked),.rejected,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
