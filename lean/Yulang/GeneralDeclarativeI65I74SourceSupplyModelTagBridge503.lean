import Yulang.GeneralDeclarativeI65I74SourceSupplyNativeCenterCounterexample503
import Yulang.GeneralDeclarativeI65I74SourceSupplyClashDispatch503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open CommonRoleOutermostResolver (All₂)
open CommonNominalFullCarrier (subtype_refl)
open GeneralDictionaryInspectionHeads215 (Tagged tagged_equivalent tag_subtype)
open GeneralDeclarativeOrigins321 (restrict_models)
open GeneralDeclarativeAliasMeaning321 (alias_sound)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open OpenTail414 (exact_expression_head_is_semantically_tagged496)
open RetainedFull445 (FullProblem)
open CandidateTape485 (OriginalRosterCell485)
open G06Scope498

/-- The physical half of the old-fit argument is already justified: the
backed row's exact tag is a semantic tag of this physical assignment. -/
theorem a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498}
    (held : KnownClash502 s key) (m : I72.Model) (fit : Fits p.old.state m) :
    Tagged (m.assignment key.originalSite).1 key.found := by
  obtain ⟨declaration,pattern,root,written,expectedCode,path,cell,patAt,argAt,address,code,first,tag,last,used,link,typed,distinct⟩ := held
  have projected := restrict_models s.backed m.assignment fit.1.1
  have same := eqv_trans (alias_sound link m.assignment projected) (projected.2 _ used)
  exact tagged_equivalent same (exact_expression_head_is_semantically_tagged496 typed _ _)

/-- What a repaired within-occurrence interpretation would have to supply.
It must link an actual candidate read to the expected tag of the exact
ordinary variable, and use old Fits, before any retained equality is added. -/
def ExpectedHeadAtOrdinarySite503 {p : FullProblem} (key : G06ConflictKey498)
    (d : Declaration) : Prop :=
  ∀ (m : I72.Model), Fits p.old.state m → ∀ (capture : Nat → Capture),
    All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head →
      Tagged (m.assignment key.originalSite).1 key.expected

theorem a_same_site_expected_head_bridge_is_sufficient_for_the_original_old_fit_obligation503
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498} {d : Declaration}
    (clash : KnownClash502 s key) (bridge : ExpectedHeadAtOrdinarySite503 (p := p) key d)
    (m : I72.Model) (fit : Fits p.old.state m) (capture : Nat → Capture) :
    ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  intro head
  have found := a_known_rigid_clash_gives_the_found_tag_at_the_real_physical_site_in_every_old_fit503
    clash m fit
  have expected := bridge m fit capture head
  obtain ⟨declaration,pattern,root,written,expectedCode,path,cell,patAt,argAt,address,code,first,tag,last,used,link,typed,distinct⟩ := clash
  exact distinct (tag_subtype found expected (subtype_refl _))

namespace NativeCenter503

theorem this_real_native_match_does_not_supply_the_missing_ordinary_bridge503 :
    ¬ ExpectedHeadAtOrdinarySite503 (p := realProblem503) clashKey503 original503 := by
  intro bridge
  exact a_same_site_expected_head_bridge_is_sufficient_for_the_original_old_fit_obligation503
    unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503
    bridge actualFit503 changed_center_does_not_prevent_a_real_old_model503 _
    the_same_original_candidate_has_a_real_declared_native_head503

theorem the_executable_clash_dispatch_has_the_same_unlinked_native_counterexample503 :
    checkSourceSupplyClash503 ledger503 clashKey503 ⟨[],[]⟩ = true ∧
    Fits realProblem503.old.state actualFit503 ∧
    All₂ (DeepHead realProblem503.old.state.core (fun _ => point503))
      realProblem503.old.root.demand.arguments original503.head := by
  refine ⟨?_,changed_center_does_not_prevent_a_real_old_model503,
    the_same_original_candidate_has_a_real_declared_native_head503⟩
  apply (compiled_clash_input_keeps_the_original_raw_root_priority_and_exact_local_token503 ..).mpr
  refine ⟨?_,unchanged_source_clash_accepts_the_ordinary_center_at_that_same_native_candidate503,rfl⟩
  rw [← g06_raw_root_test_does_not_need_a_support_table498]
  decide +kernel

end NativeCenter503
end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
