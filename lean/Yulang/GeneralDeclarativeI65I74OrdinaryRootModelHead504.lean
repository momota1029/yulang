import Yulang.GeneralDeclarativeI65I74CheckedOrdinaryRootClash504

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHeadMeaning)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralNominalCenteredHeadMatCompilerSemantics (compiled_normalized)
open GeneralDictionaryInspectionHeads215 (tagged_equivalent tag_subtype)
open CommonNominalFullCarrier (subtype_refl)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- The model-facing G05 head judgment needs a separate argument:
refuting syntactic DeepHead does not by itself refute DeepHeadMeaning. -/
theorem guarded_root_conflict_refutes_the_actual_model_head504
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (rigid : KnownClash502 s key) (root : OrdinaryRootNoWindow504 p key d)
    (m : I72.Model) (fit : Fits p.old.state m) :
    ¬ ModelHead502 p m d := by
  intro head
  obtain ⟨capture,all⟩ := head
  obtain ⟨pat,arg,code,pAt,aAt,_,noWindow,compiled,typed,path⟩ := root
  have selected := heads_at_index504 all key.headArgument aAt pAt
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503 rigid m fit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,distinct⟩ := rigid
  cases selected with
  | declared _ _ =>
      exact noWindow ⟨by assumption⟩
  | ordinary proof =>
      have normal := compiled_normalized (variables := variables capture m.assignment) compiled
      have valueAt := eqv_trans proof.1 ⟨normal.2,normal.1⟩
      have site := a_zero_action_physical_probe_preserves_ordinary_assignment_in_each_old_fit503 path m fit
      have carry := eqv_trans ⟨site.2,site.1⟩ valueAt
      have expected := tagged_equivalent carry (exact_expression_head_is_semantically_tagged496 typed _ _)
      exact distinct (tag_subtype found expected (subtype_refl _))

theorem guarded_packet_supplies_the_G05_mismatch_meaning_in_the_same_model504
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : G06FiniteWitness498)
    (hit : checkOrdinaryRootClash504 s key wire = true) (m : I72.Model) (fit : FitsFull p.state m) :
    ∃ d, LocalModelEvidence502 s m key.index key.ordinal d .rigidMismatch := by
  obtain ⟨_,⟨d,roster,root⟩,rigid,_⟩ := (guarded_positive_packet_is_exact_for_the_named_scope504 ..).mp hit
  exact ⟨d,roster,guarded_root_conflict_refutes_the_actual_model_head504 rigid root m fit.1⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
