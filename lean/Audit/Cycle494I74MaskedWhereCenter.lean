import Yulang.GeneralDeclarativeI65I74MaskedWhereCenter494
import Audit.Cycle494I74CorrelatedWhereExamples

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (Origin)
open CommonNominalFullCarrier (Ty Equivalent Subtype record mask observeTy subtype_refl common_record_mono)
open CommonNominalFullDemand (Environment ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open Checker408 (Problem)

def noCenterOrigins494 : List Origin :=
  [⟨0,[22],openTerm 20 1 2⟩,⟨6,[64],openTerm 20 7 8⟩]
def noCenterRows494 : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[(0,3),(3,6),(2,5),(5,8)]⟩,
    [openRow 0 20 1 2,intRow 1,openRow 6 20 7 8,intRow 7,
      openRow 2 99 1 10,⟨10,.primitive .emptyRecord []⟩,realUpperTail494]⟩

def noCenterProblem494 : Problem :=
  (spanBuild494 noCenterRows494 noCenterOrigins494).get (by decide +kernel)

def maskedWhereEndpointInput494 : EndpointHead423.Inputs noCenterProblem494.state.core spanRoots494 20 where
  lower := ⟨1,2,⟨0,[22],openTerm 20 1 2⟩,List.mem_cons_self,rfl,rfl,List.mem_cons_self⟩
  upper := ⟨7,8,⟨6,[64],openTerm 20 7 8⟩,List.mem_cons_of_mem _ List.mem_cons_self,rfl,rfl,by decide +kernel⟩
  bounds := ⟨.interval (by decide +kernel),.interval (by decide +kernel)⟩

def extraTail494 : Ty := record 99 (.base .int) .emptyRecord
def richCenterValue494 : Ty := record 20 (.base .int) extraTail494
def spareCenterValue494 : Ty := record 20 (.base .int) .emptyRecord

private theorem retained_extra_record_fits_width494 : Subtype extraTail494 .emptyRecord := by
  intro depth
  change CommonNominalFullDemand.ProducerLe Common.rowLe (.record 99 _ _) .emptyRecord
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs accepted
  cases rank <;> cases obs <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]
  all_goals split <;> simp_all

def unnamedCenterCarrier494 (filled : Bool) (slot : Nat) : Ty :=
  if slot = 0 then richCenterValue494
  else if slot = 3 then if filled then richCenterValue494 else spareCenterValue494
  else if slot = 6 then spareCenterValue494
  else if slot = 1 ∨ slot = 7 then .base .int
  else if slot = 2 then extraTail494 else .emptyRecord

def unnamedCenterModel494 (filled : Bool) : GeneralDeclarativeI65.I72.Model :=
  ⟨fun slot => (unnamedCenterCarrier494 filled slot,Common.rowEmpty),
    fun _ => none,
    fun slot => if slot = 0 then some (openTerm 20 1 2)
      else if slot = 6 then some (openTerm 20 7 8) else none⟩

theorem same_two_authored_endpoints_can_fit_either_actual_center494 (filled : Bool) :
    Fits noCenterProblem494.state (unnamedCenterModel494 filled) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro pair mem
    change pair ∈ [(0,3),(3,6),(2,5),(5,8)] at mem
    have width : Subtype richCenterValue494 spareCenterValue494 :=
      common_record_mono _ (subtype_refl _) retained_extra_record_fits_width494
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · cases filled
      · exact width
      · exact subtype_refl _
    · cases filled
      · exact subtype_refl _
      · exact width
    · exact retained_extra_record_fits_width494
    · exact subtype_refl _
  · intro row mem
    change row ∈ noCenterRows494.equations at mem
    simp only [noCenterRows494,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ noCenterOrigins494 at mem
    simp only [noCenterOrigins494,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> rfl

theorem both_actual_centers_reassemble_with_their_own_masks494 (filled : Bool) :
    Equivalent ((unnamedCenterModel494 filled).assignment 3).1
      (record 20 (.base .int) (mask [20] ((unnamedCenterModel494 filled).assignment 3).1)) ∧
    EndpointHead423.Meaning maskedWhereEndpointInput494 (unnamedCenterModel494 filled) :=
  original_endpoint_int_fields_reassemble_the_masked_center494 maskedWhereEndpointInput494
    (by decide +kernel) (by decide +kernel) _ (same_two_authored_endpoints_can_fit_either_actual_center494 filled)

theorem identical_endpoints_do_not_determine_the_center_mask494 :
    let m := unnamedCenterModel494 true
    let n := unnamedCenterModel494 false
    (m.assignment 0).1 = (n.assignment 0).1 ∧ (m.assignment 6).1 = (n.assignment 6).1 ∧
      ¬ Equivalent (mask [20] (m.assignment 3).1) (mask [20] (n.assignment 3).1) := by
  refine ⟨rfl,rfl,?_⟩
  intro same
  let env : Environment Common.Row := ⟨fun _ => .top,fun _ => []⟩
  have probe := GeneralDeclarativeRecordMask330.other (forbid := 20) (key := 99) (by decide) 2 0 env
      richCenterValue494 false .trivial
  have hit : ProbeAt Common.rowLe 0 env (observeTy 2 (mask [20] richCenterValue494)) (.field 99 .trivial) := by
    apply probe.mpr
    change True
    trivial
  have impossible := (producerLe_iff_probe _ _).mp (same.2 2) 0 env (.field 99 .trivial) hit
  have absent := (GeneralDeclarativeRecordMask330.other (forbid := 20) (key := 99) (by decide) 2 0 env
        spareCenterValue494 false .trivial).mp impossible
  change False at absent
  exact absent

def noCenterSpanClaim494 : RawWhereSpan494 :=
  {spanClaim494 with origins := ⟨0,1,1⟩}

theorem original_raw_span_cannot_assume_a_materialized_center494 :
    RepeatedCenters421.checkRange noCenterProblem494.state spanRoots494 ∧
    RepeatedCenters421.checkRange noCenterProblem494.state spanWorlds494 ∧
    noCenterSpanClaim494.checkAt noCenterProblem494 .lower = true ∧
    noCenterSpanClaim494.checkAt noCenterProblem494 .upper = true ∧
    noCenterSpanClaim494.checkAt noCenterProblem494 .actual = false ∧
    checkOriginalRawWhereSpan494 noCenterProblem494 noCenterSpanClaim494 = false := by
  decide +kernel

#print axioms authored_literal_integer_field_fits494
#print axioms original_endpoint_int_fields_reassemble_the_masked_center494
#print axioms same_two_authored_endpoints_can_fit_either_actual_center494
#print axioms both_actual_centers_reassemble_with_their_own_masks494
#print axioms identical_endpoints_do_not_determine_the_center_mask494
#print axioms original_raw_span_cannot_assume_a_materialized_center494
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
