import Yulang.GeneralDeclarativeI65I74TypedHeadMismatchBoundary496
import Yulang.GeneralDeclarativeI65I74KnownFieldWhereExamplesFixture498

set_option maxHeartbeats 10000000
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open CommonNominalFullCarrier (Ty Subtype subtype_refl record pair)
open CommonNominalFullDemand (ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open CommonRoleOutermostResolver (All₂)
open RetainedFull445 (liftProblem FullProblem)
open Checker408 (Problem)

def semanticPairPayload496 : Expr := .primitive .pair [
  .primitive (.scalar .int) [],.primitive (.scalar .str) []]
def wrongArityStrPayload496 : Expr := .primitive (.scalar .str) [.variable 91]

def malformedFieldRows496 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[⟨2,wrongArityStrPayload496⟩]⟩
def malformedFieldTable496 : Table := ⟨malformedFieldRows496.equations,[],[]⟩
def malformedFieldAttached496 : Attached malformedFieldRows496 malformedFieldTable496 :=
  ⟨fun _ h => h,by simp [malformedFieldTable496]⟩
def malformedFieldModel496 : GeneralNominalCommonBridge.Assignment :=
  fun _ => (.bottom,Common.rowEmpty)

theorem erroneous_primitive_arity_has_a_raw_tag_but_bottom_semantics496 :
    Knows (restriction (support malformedFieldAttached496)) 2 (.primitive (.scalar .str) 1) ∧
    GeneralDeclarativeHead320.Models malformedFieldRows496 malformedFieldModel496 ∧
    Subtype (malformedFieldModel496 2).1 (.base .int) ∧
    checkBackedTypedNonInt496 malformedFieldRows496 malformedFieldTable496 2 = false := by
  have fits : GeneralDeclarativeHead320.Models malformedFieldRows496 malformedFieldModel496 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro row there; cases there
    · intro row there; cases there
    · intro row there
      change row ∈ [⟨2,wrongArityStrPayload496⟩] at there
      cases List.mem_singleton.mp there
      exact ⟨subtype_refl _,subtype_refl _⟩
  refine ⟨GeneralDeclarativeLowerKnown321.knows_row (code := wrongArityStrPayload496)
    ((GeneralDeclarativeWitnessOrigins350.visible_iff malformedFieldAttached496 _).mpr (by decide +kernel)) rfl,
    fits,?_,by decide +kernel⟩
  intro depth
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs accepted
  cases depth <;> cases rank <;> cases obs <;> trivial

def pairFieldRows496 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[openRow 0 20 1 2,⟨1,semanticPairPayload496⟩]⟩
def actualPairPoint496 : Problem := (build [original] pairFieldRows496).get rfl
def actualPairPointFull496 : FullProblem := liftProblem actualPairPoint496
def pairTable496 (owners : List Nat) : Table := ⟨[],[(⟨1,semanticPairPayload496⟩,77)],owners⟩
def pairAttached496 (owners : List Nat) :
    Attached actualPairPoint496.state.core.current.ordinary (pairTable496 owners) :=
  ⟨by simp [pairTable496],by
    intro q row
    cases List.mem_singleton.mp row
    exact List.mem_cons_of_mem _ List.mem_cons_self⟩

def actualPairValue496 : Ty := pair (.base .int) (.base .str)
def pairCarrier496 (n : Nat) : Ty :=
  if n = 0 then record 20 actualPairValue496 .emptyRecord
  else if n = 1 then actualPairValue496 else .emptyRecord

def pairPointModel496 : I72.Model :=
  ⟨fun n => (pairCarrier496 n,Common.rowEmpty),fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2) else none⟩

theorem same_old_open_shape_can_fit_a_structurally_nonint_field496 :
    Fits actualPairPoint496.state pairPointModel496 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; cases mem
  · intro pair mem; cases mem
  · intro row mem
    change row ∈ [openRow 0 20 1 2,⟨1,semanticPairPayload496⟩] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; cases mem
  · intro row mem
    change row ∈ ([⟨0,[22],openTerm 20 1 2⟩] : List GeneralDeclarativeI65.Origin) at mem
    cases List.mem_singleton.mp mem
    rfl

theorem actual_pair_mismatch_is_positive_only_when_its_original_row_is_available496 :
    checkBackedTypedNonInt496 actualPairPoint496.state.core.current.ordinary (pairTable496 []) 1 = false ∧
    checkBackedTypedNonInt496 actualPairPoint496.state.core.current.ordinary (pairTable496 [77]) 1 = true ∧
    checkBackedScalarConflict496 actualPairPoint496.state.core.current.ordinary (pairTable496 [77]) 1 = false ∧
    ∃ d, CandidateTape485.OriginalRosterCell485 actualPairPointFull496 0 (0,d) ∧
      ∀ capture : Nat → Capture, ¬ All₂ (DeepHead actualPairPoint496.state.core capture)
          actualPairPoint496.root.demand.arguments d.head := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have locator : OriginalFieldLocator496 actualPairPointFull496 strSpan494 actualConflictClaim494 :=
    (check_original_field_locator_exact496 ..).mp (by decide +kernel)
  obtain ⟨d,cell,notRead⟩ := positive_typed_mismatch_excludes_that_original_where_head496
    locator (pairAttached496 [77]) (by decide +kernel)
  exact ⟨d,cell,notRead _ same_old_open_shape_can_fit_a_structurally_nonint_field496⟩

#print axioms existing_backed_scalar_mismatch_is_retained_by_the_typed_test496
#print axioms a_typed_mismatch_does_not_override_a_fitting_original_int_field496
#print axioms exact_expression_head_is_semantically_tagged496
#print axioms checked_typed_nonint_reads_the_actual_supported_head496
#print axioms a_backed_exact_expression_head_refutes_literal_int_in_every_model496
#print axioms positive_typed_mismatch_excludes_that_original_where_head496
#print axioms erroneous_primitive_arity_has_a_raw_tag_but_bottom_semantics496
#print axioms same_old_open_shape_can_fit_a_structurally_nonint_field496
#print axioms actual_pair_mismatch_is_positive_only_when_its_original_row_is_available496
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
