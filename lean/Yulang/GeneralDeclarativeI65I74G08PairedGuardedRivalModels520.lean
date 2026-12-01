import Yulang.GeneralDeclarativeI65I74G08GuardedOriginalModels520
import Yulang.GeneralDeclarativeCommitCoverage344

set_option maxHeartbeats 32000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502 GuardedSourceClash507 ModelHead502
  guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507
  a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503
  same_original_written_and_physical_probes_carry_the_same_old_model_value504)
open G06Scope498 (G06ConflictKey498)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (SourceHead declared_application_not_ordinary)
open GeneralDeclarativeHead320 (environment byMode)
open GeneralNominalCenteredHeadMatExpressions (translate value translate_complete)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized translate_value)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeNormalizeCovered322 (normalize_covered)
open GeneralDictionaryInspectionHeads215 (tag_subtype tagged_equivalent)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)
open CandidateTape485

/-- This uses the entire paired written/physical path, rather than
guessing what a nested conflict says about a whole-plain candidate. A
raw old conflict lacking its I-103 guard is never an assessment here. -/
theorem a_guarded_paired_source_clash_excludes_whole_plain_at_any_actual_argument_in_every_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {d : Declaration} {key : G06ConflictKey498}
    (roster : OriginalRosterCell485 p key.index (key.ordinal,d)) (guarded : GuardedSourceClash507 s key)
    (m : I72.Model) (fit : Fits p.old.state m) (rows : List GeneralDeclarativeHead320.Equation) :
    ¬ Nonempty (PlainCandidateAtOriginalSlot518 p rows key.ordinal d) := by
  rintro ⟨whole⟩
  have known := guarded.1
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503 known m fit
  obtain ⟨other,pattern,arg,written,leaf,path,cell,headAt,argAt,_,compiled,atLeaf,expected,atSite,
    _,_,_,different⟩ := known
  have exactDecl : other = d := congrArg Prod.snd (Option.some.inj
    (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell).symm.trans
      ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster)))
  subst other
  have index : key.headArgument < p.old.root.demand.arguments.length :=
    (List.getElem?_eq_some_iff.mp argAt).1
  obtain ⟨raw, originalArg, normalized,rawAt,originalAt,normCompiled,truth⟩ :=
    all_arguments_of_the_admitted_plain_candidate_have_original_head_meaning_together518
      whole.completeHead m fit ⟨_,index⟩
  change whole.frame.decl.head[key.headArgument]? = some raw at rawAt
  change p.old.root.demand.arguments[key.headArgument]? = some originalArg at originalAt
  rw [whole.exactDecl,headAt] at rawAt
  rw [argAt] at originalAt
  cases Option.some.inj rawAt
  cases Option.some.inj originalAt
  let assignment := fun md n => environment m.assignment md (byMode (whole.frame.names.input n) md)
  have sameMeaning := compiled_normalized (variables:=assignment) compiled
  rw [← translate_value (variables:=assignment) _ normCompiled] at sameMeaning
  have candidateAt : CommonNominalFullCarrier.Equivalent (m.assignment arg.center).1
      (value assignment .actual normalized) := truth .actual
  have bridge := same_original_written_and_physical_probes_carry_the_same_old_model_value504
    m.assignment fit.1.1 assignment atLeaf atSite (eqv_trans sameMeaning ⟨candidateAt.2,candidateAt.1⟩)
  have target := tagged_equivalent ⟨bridge.2,bridge.1⟩
    (exact_expression_head_is_semantically_tagged496 expected assignment .actual)
  exact different (tag_subtype found target (CommonNominalFullCarrier.subtype_refl _))

theorem every_raw_ordinary_translation_of_a_source_head_excludes_the_approved_named_join_lane520
    {p : FullProblem} {d : Declaration} {i : Nat} {pattern : GeneralDeclarationPatterns.Pattern} {code}
    (atHead : d.head[i]? = some pattern)
    (compiled : translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) pattern = some code) :
    ¬ Nonempty (GeneralDeclarativeWitnessDeclaredState357.Joined p.old.state.core.current p.old.root.demand d) := by
  rintro ⟨old⟩
  rw [old.head] at atHead
  cases j : i with
  | zero =>
    have same : old.written = pattern := by simpa [j] using atHead
    obtain ⟨norm,translated⟩ := translate_complete (normalize_covered
      (GeneralDeclarativeCommitCoverage344.used pattern compiled))
    rw [←same,old.normalized] at translated
    have excluded := declared_application_not_ordinary
      (s:=p.old.state.core) (ps:=[.var old.firstBinder]) (old.co ▸ old.use.sourced)
    simp only [translate.eq_4,translate.eq_5,excluded,bind,Option.bind] at translated
    cases translated
  | succ n => simp [j] at atHead

/-- Semantic strengthening only. The outer-only ready report still
requires its explicit direct-center witness. This theorem does not
install a fallback for a missing or withheld nested receipt. -/
theorem all_guarded_paired_source_rivals_have_no_old_named_or_new_plain_match_in_any_old_fit520
    {p : FullProblem} {s : SourceLedger502 p} {d : Declaration} {key : G06ConflictKey498}
    (roster : OriginalRosterCell485 p key.index (key.ordinal,d)) (guarded : GuardedSourceClash507 s key)
    (m : I72.Model) (fit : Fits p.old.state m) :
    NoSupportedOriginalNamedCandidate520 p d key.ordinal := by
  refine ⟨?_,fun rows =>
    a_guarded_paired_source_clash_excludes_whole_plain_at_any_actual_argument_in_every_old_fit520
      roster guarded m fit rows⟩
  rintro ⟨candidate⟩
  cases candidate with
  | ordered names proof =>
    exact guarded_source_clash_refutes_the_same_actual_head_in_every_old_fit507 roster guarded m fit
      ⟨names,GeneralDeclarativeI65.deep_heads_sound proof m fit⟩
  | joined old =>
    obtain ⟨other,pattern,_,code,_,_,cell,atHead,_,_,compiled,_,_,_,_,_,_,_⟩ := guarded.1
    have exactDecl : other = d := congrArg Prod.snd (Option.some.inj
      (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr cell).symm.trans
        ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster)))
    subst other
    exact every_raw_ordinary_translation_of_a_source_head_excludes_the_approved_named_join_lane520
      (p:=p) atHead compiled ⟨old⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
