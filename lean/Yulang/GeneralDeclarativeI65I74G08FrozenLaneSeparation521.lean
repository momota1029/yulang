import Yulang.GeneralDeclarativeI65I74G08FixedGuardedBoundary521

set_option maxHeartbeats 35000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open CandidateTape485
open GeneralDeclarativeI65 (declared_application_not_ordinary)
open GeneralDeclarationPatterns (normalize)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)

/-- The lane discriminator is the original written head and its
authored constructor mode, not the checker that happened to run first. -/
theorem the_same_actual_written_argument_cannot_have_both_fixed_plain_and_native_sources521
    {p : FullProblem} {s : SourceLedger502 p} {rp : G08PlainReport521} {rn : G08NominalReport521}
    (plain : G08PlainSource521 p s rp) (nominal : G08NominalSource521 p rn)
    (sameVisible : rp.visible = rn.visible) (sameArg : rp.localReport.argument = rn.argument) : False := by
  have left := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr plain.seat
  have right := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr nominal.seat
  rw [sameVisible] at left
  have decl : plain.decl = nominal.decl := congrArg Prod.snd (Option.some.inj (left.symm.trans right))
  have written := plain.headAt
  rw [sameArg,decl,nominal.headAt] at written
  have norm := translated_normalized_g08_head_is_the_original_tag_and_no_new_constructor517
    (authoredRegistry p.old.state.core.current).constructors
    (interpretation p.old.state.core.current.environment.source.snapshot) rp.localReport.tag plain.written
  rw [← Option.some.inj written,nominal.normalized] at norm
  have excluded := declared_application_not_ordinary
    (s:=p.old.state.core) (ps:=[.var nominal.firstBinder]) (nominal.covariantMode ▸ nominal.use.sourced)
  simp only [translate.eq_4,translate.eq_5,excluded,bind,Option.bind] at norm
  cases norm

theorem exact_finite_acceptance_has_no_native_plain_switch_at_same_actual_argument521
    (p : FullProblem) (s : SourceLedger502 p) (rp : G08PlainReport521) (rn : G08NominalReport521)
    (visible : rp.visible = rn.visible) (arg : rp.localReport.argument = rn.argument)
    (wp wn : List Nat) (accepted : checkFinitePlain521 p s rp wp = true) :
      checkFiniteNominal521 p rn wn = false := by
  apply Bool.eq_false_iff.mpr
  intro also
  obtain ⟨plain⟩ := (the_finite_plain_clause_is_exact_for_the_fixed_independent_source_without_a_join_row521 p s rp).mp
    ⟨wp,accepted⟩
  obtain ⟨nominal⟩ := (the_finite_nominal_clause_is_exact_for_the_fixed_independent_original_source521 p rn).mp
    ⟨wn,also⟩
  exact the_same_actual_written_argument_cannot_have_both_fixed_plain_and_native_sources521 plain nominal visible arg

/-- A second native packet with the same written report, even when
there are alias endpoint slots, cannot change the model value seen at
any of the three original observation positions. -/
theorem any_two_native_witnesses_for_the_same_report_have_the_same_payload_values_in_each_old_fit521
    {p : FullProblem} {r : G08NominalReport521} (a b : G08NominalSource521 p r)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ∀ mode : Mode, (m.assignment (byMode a.whole mode)).1 = (m.assignment (byMode b.whole mode)).1 := by
  intro mode
  have sameArg : a.arg = b.arg := Option.some.inj (a.actual.symm.trans b.actual)
  obtain ⟨av,ah,_,_,aa⟩ := (the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521 a m fit).1 mode
  obtain ⟨bv,bh,_,_,ba⟩ := (the_fixed_nominal_meaning_uses_only_the_original_authored_view_in_every_old_fit521 b m fit).1 mode
  rw [sameArg,bh] at ah
  cases Option.some.inj ah
  exact Sum.inl.inj (List.cons.inj (aa.symm.trans ba)).1

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
