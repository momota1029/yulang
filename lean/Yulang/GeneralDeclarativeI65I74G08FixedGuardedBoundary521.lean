import Yulang.GeneralDeclarativeI65I74G08OrderedFrozenGroups521
import Yulang.GeneralDeclarativeI65I74G08FixedMeanings521
import Yulang.GeneralDeclarativeI65I74G08WholeCaptureScope517
import Yulang.GeneralDeclarativeI65I74G08PairedGuardedRivalModels520

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 GuardedSourceClash507
  a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503
  same_original_written_and_physical_probes_carry_the_same_old_model_value504)
open G06Scope498 (G06ConflictKey498)
open GeneralDeclarativeI65 (declared_application_not_ordinary)
open GeneralNominalCenteredHeadMatExpressions (translate value translate_complete)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized translate_value)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans variant_congr)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeNormalizeCovered322 (normalize_covered)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_equivalent)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)
open CandidateTape485
open CommonNominalFullCarrier (Equivalent variant subtype_refl)

/-- A guarded path at a different argument says nothing about this group.
At the same address, even the plain lane without a syntactic join row
has a full model interpretation for the original written tag path. -/
theorem a_guarded_clash_at_the_same_original_argument_excludes_fixed_whole_plain_in_every_old_fit521
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {r : G08PlainReport521}
    (guarded : GuardedSourceClash507 s key)
    (visible : key.index = r.visible) (ordinal : key.ordinal = r.localReport.declaration)
    (argument : key.headArgument = r.localReport.argument)
    (m : I72.Model) (fit : Fits p.old.state m) : ¬ Nonempty (G08PlainSource521 p s r) := by
  rintro ⟨j⟩
  have known := guarded.1
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503 known m fit
  obtain ⟨other,pattern,arg,written,leaf,path,cell,headAt,argAt,_,compiled,atLeaf,expected,atSite,
    _,_,_,different⟩ := known
  rw [visible,ordinal] at cell
  have sameDecl : other = j.decl := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat)))
  rw [argument,sameDecl,j.headAt] at headAt
  rw [argument,j.actual] at argAt
  cases Option.some.inj headAt
  cases Option.some.inj argAt
  let a := wholePlainModelEnvironment517 j.written j.whole m
  let cat := (authoredRegistry p.old.state.core.current).constructors
  let interp := interpretation p.old.state.core.current.environment.source.snapshot
  have normCompiled := translated_normalized_g08_head_is_the_original_tag_and_no_new_constructor517
    cat interp r.localReport.tag j.written
  have sameMeaning := compiled_normalized (variables:=a) compiled
  rw [← translate_value (variables:=a) _ normCompiled] at sameMeaning
  have payload := the_same_literal_full_capture_is_read_in_each_original_model_mode517 j.written j.whole m .actual
  change Equivalent (value a .actual (normalizedPlainPayloadCode517 j.written))
    (m.assignment j.whole.center).1 at payload
  have lifted : Equivalent (value a .actual (.variant r.localReport.tag (normalizedPlainPayloadCode517 j.written)))
      (variant r.localReport.tag (m.assignment j.whole.center).1) := by
    exact variant_congr _ payload
  have actual := (the_fixed_plain_meaning_holds_at_every_original_coordinate_in_every_old_fit521 j m fit).1 .actual
  have actualCode := eqv_trans actual ⟨lifted.2,lifted.1⟩
  have bridge := same_original_written_and_physical_probes_carry_the_same_old_model_value504
    m.assignment fit.1.1 a atLeaf atSite (eqv_trans sameMeaning ⟨actualCode.2,actualCode.1⟩)
  have target := tagged_equivalent ⟨bridge.2,bridge.1⟩
    (exact_expression_head_is_semantically_tagged496 expected a .actual)
  exact different (tag_subtype found target (subtype_refl _))

/-- An ordinary raw translation is incompatible with a native source
observation at exactly this argument of the same written declaration. -/
theorem a_guarded_ordinary_clash_at_the_same_original_argument_cannot_be_the_fixed_native_lane521
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {r : G08NominalReport521}
    (guarded : GuardedSourceClash507 s key)
    (visible : key.index = r.visible) (ordinal : key.ordinal = r.raw)
    (argument : key.headArgument = r.argument) : ¬ Nonempty (G08NominalSource521 p r) := by
  rintro ⟨j⟩
  obtain ⟨other,pattern,_,_,_,_,cell,headAt,_,_,compiled,_,_,_,_,_,_⟩ := guarded.1
  rw [visible,ordinal] at cell
  have sameDecl : other = j.decl := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr j.seat)))
  rw [argument,sameDecl,j.headAt] at headAt
  cases Option.some.inj headAt
  obtain ⟨_,translated⟩ := translate_complete
    (normalize_covered (GeneralDeclarativeCommitCoverage344.used j.written compiled))
  rw [j.normalized] at translated
  have excluded := declared_application_not_ordinary
    (s:=p.old.state.core) (ps:=[.var j.firstBinder]) (j.covariantMode ▸ j.use.sourced)
  simp only [translate.eq_4,translate.eq_5,excluded,bind,Option.bind] at translated
  cases translated


theorem a_frozen_group_at_this_frame_excludes_a_guarded_negative_at_the_same_argument_in_every_old_fit521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : GeneralDeclarativeI65.AuthoredBodyFrame393 p.old.state.core p.old.root} {vis n report}
    (group : G08GroupAtFrame521 s f vis n report) {key : G06ConflictKey498}
    (visible : key.index = vis) (original : key.ordinal = f.ordinal) (argument : key.headArgument = n)
    (m : I72.Model) (fit : Fits p.old.state m) : ¬ GuardedSourceClash507 s key := by
  intro clash
  cases group with
  | plain v a j body =>
    exact a_guarded_clash_at_the_same_original_argument_excludes_fixed_whole_plain_in_every_old_fit521
      clash (visible.trans v.symm) (original.trans body.1) (argument.trans a.symm) m fit ⟨j⟩
  | nominal v a j body =>
    exact a_guarded_ordinary_clash_at_the_same_original_argument_cannot_be_the_fixed_native_lane521
      clash (visible.trans v.symm) (original.trans body.1) (argument.trans a.symm) ⟨j⟩

theorem none_of_the_positions_in_the_original_complete_frozen_tape_can_also_hold_a_guarded_negative521
    {p : FullProblem} {s : SourceLedger502 p}
    {f : GeneralDeclarativeI65.AuthoredBodyFrame393 p.old.state.core p.old.root} {vis reports}
    (t : OrderedFrozenGroups521 s f vis 0 reports)
    (complete : reports.length = p.old.root.demand.arguments.length)
    {key : G06ConflictKey498} (visible : key.index = vis) (original : key.ordinal = f.ordinal)
    (argument : key.headArgument < p.old.root.demand.arguments.length)
    (m : I72.Model) (fit : Fits p.old.state m) : ¬ GuardedSourceClash507 s key := by
  have within : key.headArgument < reports.length := complete.symm ▸ argument
  obtain ⟨here,_⟩ := every_independently_read_argument_from_the_mixed_group_tape_has_original_meaning_in_an_old_fit521
    t m fit key.headArgument (List.getElem?_eq_some_iff.mpr ⟨within,rfl⟩)
  exact a_frozen_group_at_this_frame_excludes_a_guarded_negative_at_the_same_argument_in_every_old_fit521
    here visible original (Nat.zero_add _).symm m fit

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
