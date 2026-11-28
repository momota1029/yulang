import Yulang.GeneralDeclarativeI65I74CorrelatedWhereFrame494
import Audit.Cycle414I74OpenTailSpecX4
import Yulang.CommonNominalFullConstructors

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 Origin)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (Supported from_source restriction)
open GeneralDeclarativeLowerKnown321 (Knows Ready Delayed knows_row Alias)
open GeneralDeclarativeBounds319 (Bound)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeK2Graph321 (Shape)
open GeneralDeclarativeGraphRows321 (literal_head observed)
open RetainedFull445 (liftProblem FullProblem)
open List410 (ExactEscapeWire)
open Checker408 (Problem)

def spanArbitraryPlacement494 : GeneralDeclarativeEmissionForest322.Placement :=
  ⟨fun c i => ⟨c.id+i+111,c.id+i+112,c.id+i+113⟩, fun c i => c.id+i+114⟩

def spanRoots494 : Capture := ⟨0,3,6⟩
def spanWorlds494 : Capture := ⟨2,5,8⟩
def spanClaim494 : RawWhereSpan494 := ⟨spanRoots494,20,⟨1,4,7⟩,spanWorlds494,⟨0,1,2⟩⟩
def spanEscape494 : ExactEscapeWire := ⟨[0,1,2,3,4,5,6,7,8],[0,1,1,2,2,2,2,2,2]⟩
def spanOrigins494 : List Origin :=
  [⟨0,[22],openTerm 20 1 2⟩,⟨3,[39],openTerm 20 4 5⟩,⟨6,[64],openTerm 20 7 8⟩]
def realUpperTail494 : Equation := ⟨8,.primitive .emptyRecord []⟩
def realCenterTail494 : Equation := ⟨5,.primitive .emptyRecord []⟩
def spanRows494 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[(0,3),(3,6),(2,5),(5,8)]⟩,
   [openRow 0 20 1 2,intRow 1,openRow 3 20 4 5,intRow 4,
    openRow 6 20 7 8,intRow 7,realUpperTail494,realCenterTail494]⟩

def spanBuild494 (rows : GeneralDeclarativeHead320.State := spanRows494)
    (origins : List Origin := spanOrigins494) (root : Capture := spanRoots494) : Option Problem :=
  (build [decoy,original] rows origins).map fun old =>
    {old with root := ⟨[61,89],⟨7,[root],[]⟩⟩}

def spanMenuClaim494 : RawTailCandidateClaim493 := ⟨1,1,9,8,66⟩

def testedSpanOpt494 (p : Option Problem := spanBuild494)
    (span : RawWhereSpan494 := spanClaim494) (claim : RawTailCandidateClaim493 := spanMenuClaim494)
    (esc : ExactEscapeWire := spanEscape494) : Bool :=
  (p.map fun old => checkOriginalCorrelatedIsolatedTail494 (liftProblem old) span claim esc).getD false

def observedSpan494 : Problem := spanBuild494.get (by decide +kernel)
def fullSpan494 : FullProblem := liftProblem observedSpan494

def spanSources494 (complete : Nat → Prop) : Supported spanRows494 complete where
  derivesFrom := fun e o => e ∈ spanRows494.equations ∧ o = .source
  ordinary := And.left

theorem actual_three_position_record_passes_with_two_known_higher_tails494 :
    testedSpanOpt494 spanBuild494 = true := by decide +kernel

theorem actual_endpoints_cannot_be_replaced_with_another_capture_or_repositioned_clauses494 :
    testedSpanOpt494 spanBuild494 {spanClaim494 with tail := ⟨2,8,5⟩} = false ∧
    testedSpanOpt494 spanBuild494 {spanClaim494 with tail := ⟨8,5,8⟩} = false ∧
    testedSpanOpt494 spanBuild494 {spanClaim494 with origins := ⟨0,2,1⟩} = false ∧
    testedSpanOpt494 spanBuild494 spanClaim494 {spanMenuClaim494 with clause := 0} = false ∧
    testedSpanOpt494 spanBuild494 spanClaim494 {spanMenuClaim494 with ordinal := 0} = false ∧
    testedSpanOpt494 spanBuild494 spanClaim494 {spanMenuClaim494 with index := 0} = false ∧
    testedSpanOpt494 (spanBuild494 spanRows494 spanOrigins494 ⟨0,9,6⟩) = false := by decide +kernel

def absentCenterRows494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := [openRow 0 20 1 2,intRow 1,openRow 6 20 7 8,intRow 7,realUpperTail494]}
def untrackedTailRows494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with normal := ⟨[],[(0,3),(3,6),(2,5)]⟩}
def wrongCentralField494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := [openRow 0 20 1 2,intRow 1,openRow 3 20 4 5,
    ⟨4,.primitive .emptyRecord []⟩,openRow 6 20 7 8,intRow 7,realUpperTail494,realCenterTail494]}

theorem center_and_interval_constraints_are_not_invented494 :
    testedSpanOpt494 (spanBuild494 absentCenterRows494) = false ∧
    testedSpanOpt494 (spanBuild494 untrackedTailRows494) = false ∧
    testedSpanOpt494 (spanBuild494 wrongCentralField494) = false := by decide +kernel

def knownLowerSpanRows494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := spanRows494.equations ++ [⟨2,.primitive .emptyRecord []⟩]}
def mutualUpperSpanRows494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with normal := ⟨[],spanRows494.normal.intervals ++ [(8,2)]⟩}
def cyclicOriginalSpanRows494 : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := spanRows494.equations ++ [⟨0,.variant 55 (.variable 0)⟩]}

theorem actual_known_lower_mutual_alias_and_root_cycle_all_fail_isolation494 :
    testedSpanOpt494 (spanBuild494 knownLowerSpanRows494) = false ∧
    testedSpanOpt494 (spanBuild494 mutualUpperSpanRows494) = false ∧
    testedSpanOpt494 (spanBuild494 cyclicOriginalSpanRows494) = false := by decide +kernel

theorem upper_proof_is_available_but_actual_correlated_request_is_delayed494
    (completed : Nat → Prop) :
    Knows (restriction (spanSources494 completed)) 8 (.primitive .emptyRecord 0) ∧
    Knows (restriction (spanSources494 completed)) 5 (.primitive .emptyRecord 0) ∧
    Delayed (spanSources494 completed) (spanWhereQuery494 fullSpan494 spanClaim494).demand := by
  have accept : checkOriginalCorrelatedIsolatedTail494 fullSpan494 spanClaim494
      spanMenuClaim494 spanEscape494 = true := by decide +kernel
  exact ⟨knows_row (code := .primitive .emptyRecord []) (from_source _ ⟨by decide +kernel,rfl⟩) rfl,
    knows_row (code := .primitive .emptyRecord []) (from_source _ ⟨by decide +kernel,rfl⟩) rfl,
    (original_span_where_delayed_iff_lower_unknown494 _ _ _).mpr
      (checked_span_tail_has_no_available_lower_constructor494 accept (spanSources494 completed))⟩

theorem exact_where_ordinal_is_not_its_authored_id_and_the_inputs_are_not_a_point494
    (completed : Nat → Prop) :
    ∃ f : AuthoredBodyFrame393 observedSpan494.state.core observedSpan494.root,
      f.ordinal = 1 ∧ f.decl.requirements[0]? = some (tailRequirement 7 8 66) ∧
      frameWhereKids400 f = [⟨[61,89,0],⟨7,[⟨2,5,8⟩],[]⟩⟩] ∧
      Delayed (spanSources494 completed) (spanWhereQuery494 fullSpan494 spanClaim494).demand := by
  have accept : checkOriginalCorrelatedIsolatedTail494 fullSpan494 spanClaim494
      spanMenuClaim494 spanEscape494 = true := by decide +kernel
  obtain ⟨f,_,ord,_,_,written,kids,delay⟩ :=
    checked_correlated_where_frame_keeps_inputs_and_delays494 accept spanArbitraryPlacement494
      (spanSources494 completed)
  exact ⟨f,ord,written,kids,delay⟩

theorem lower_really_knows_upper_constructor_after_adding_reverse_interval494 :
    Knows mutualUpperSpanRows494 2 (.primitive .emptyRecord 0) := by
  have u : Bound mutualUpperSpanRows494.normal 2 8 := .trans (.interval (by decide +kernel : (2,5) ∈ _))
    (.interval (by decide +kernel : (5,8) ∈ _))
  have l : Bound mutualUpperSpanRows494.normal 8 2 := .interval (by decide +kernel)
  exact GeneralDeclarativeLowerKnown321.knows_alias (.bounds u l)
    (knows_row (code := .primitive .emptyRecord []) (by decide +kernel) rfl)

theorem spoofed_pending_input_really_has_raw_root_cycle494 :
    AliasCycle cyclicOriginalSpanRows494 (observed cyclicOriginalSpanRows494) 0 := by
  refine ⟨0,0,⟨.variant 55 0,literal_head (exp := .variant 55 (.variable 0)) ?_ rfl,?_⟩,
    .refl _,GeneralDeclarativeLowerKnown321.alias_refl _⟩
  · decide +kernel
  · simp [Shape.children]

#print axioms actual_three_position_record_passes_with_two_known_higher_tails494
#print axioms actual_endpoints_cannot_be_replaced_with_another_capture_or_repositioned_clauses494
#print axioms center_and_interval_constraints_are_not_invented494
#print axioms actual_known_lower_mutual_alias_and_root_cycle_all_fail_isolation494
#print axioms upper_proof_is_available_but_actual_correlated_request_is_delayed494
#print axioms exact_where_ordinal_is_not_its_authored_id_and_the_inputs_are_not_a_point494
#print axioms lower_really_knows_upper_constructor_after_adding_reverse_interval494
#print axioms spoofed_pending_input_really_has_raw_root_cycle494
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open CommonNominalFullCarrier (Ty Subtype Equivalent record subtype_refl common_record_mono)
open GeneralDeclarativeLowerKnown321 (Delayed)
open GeneralDeclarativeHead320 (byMode)
open GeneralNominalMaterialization (Mode)

def spanCarrier494 (residual : Ty) (slot : Nat) : Ty :=
  if slot = 0 then record 20 (.base .int) residual
  else if slot = 3 ∨ slot = 6 then record 20 (.base .int) .emptyRecord
  else if slot = 1 ∨ slot = 4 ∨ slot = 7 then .base .int
  else if slot = 2 then residual else .emptyRecord

def spanModel494 (residual : Ty) : GeneralDeclarativeI65.I72.Model :=
  ⟨fun slot => (spanCarrier494 residual slot,Common.rowEmpty),
    fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2)
      else if slot = 3 then some (openTerm 20 4 5)
      else if slot = 6 then some (openTerm 20 7 8) else none⟩

private theorem span_fits_for_each_width_subtype494 (residual : Ty)
    (below : Subtype residual .emptyRecord) :
    Fits observedSpan494.state (spanModel494 residual) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro pair mem
    change pair ∈ [(0,3),(3,6),(2,5),(5,8)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact common_record_mono _ (subtype_refl _) below
    · exact subtype_refl _
    · exact below
    · exact subtype_refl _
  · intro row mem
    change row ∈ spanRows494.equations at mem
    simp only [spanRows494,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ spanOrigins494 at mem
    simp only [spanOrigins494,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> rfl

theorem same_raw_span_has_two_semantically_distinct_fitting_lower_tails494  :
    ∃ left right : GeneralDeclarativeI65.I72.Model,
      Fits observedSpan494.state left ∧ Fits observedSpan494.state right ∧
      (left.assignment 2).1 = .emptyRecord ∧
      (right.assignment 2).1 = CommonNominalFullCarrier.exactEmpty ∧
      ¬ Equivalent (left.assignment 2).1 (right.assignment 2).1 ∧
      (left.assignment 5).1 = (right.assignment 5).1 ∧
      (left.assignment 8).1 = (right.assignment 8).1 := by
  refine ⟨spanModel494 .emptyRecord,spanModel494 (CommonNominalFullCarrier.exactEmpty),
    span_fits_for_each_width_subtype494 _ (subtype_refl _),span_fits_for_each_width_subtype494 _
      CommonNominalFullCarrier.exactEmpty_below_width,
    rfl,rfl,?_,rfl,rfl⟩
  exact fun same => CommonNominalFullCarrier.exactEmpty_not_equivalent_width ⟨same.2,same.1⟩

theorem the_retained_where_query_does_not_force_a_single_lower_value494
    (done : Nat → Prop)  :
    Delayed (spanSources494 done) (spanWhereQuery494 fullSpan494 spanClaim494).demand ∧
    ¬ ∃ value : Ty, ∀ m : GeneralDeclarativeI65.I72.Model, Fits observedSpan494.state m →
      Equivalent (m.assignment spanClaim494.tail.lower).1 value := by
  refine ⟨(upper_proof_is_available_but_actual_correlated_request_is_delayed494 done).2.2,?_⟩
  rintro ⟨value,fixed⟩
  obtain ⟨left,right,l,r,_,_,different,_,_⟩ := same_raw_span_has_two_semantically_distinct_fitting_lower_tails494
  have first : Equivalent (left.assignment 2).1 value := fixed left l
  have second : Equivalent (right.assignment 2).1 value := fixed right r
  exact different (GeneralNominalCenteredHeadMatPatternSemantics.eqv_trans first ⟨second.2,second.1⟩)

#print axioms same_raw_span_has_two_semantically_distinct_fitting_lower_tails494
#print axioms the_retained_where_query_does_not_force_a_single_lower_value494
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
