import Yulang.GeneralDeclarativeI65I74OriginalMaskTriplet495
import Audit.Cycle495I74BackedAliasPathExamples

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
open GeneralDeclarativeI65 (Origin AuthoredBodyFrame393 frameWhereKids400)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support)
open GeneralDeclarativeLowerKnown321 (Ready)
open CommonNominalFullCarrier (Ty Equivalent Subtype record mask subtype_refl common_record_mono)
open CommonNominalFullDemand (ProbeAt ProbeStep MaskedProbeStep producerLe_iff_probe)
open RetainedFull445 (liftProblem FullProblem)
open Checker408 (Problem)

def lowerViaOutputAlias495 : Equation := ⟨9,.variable 2⟩
def lowerOrdinaryValue495 (key : Nat) : Equation := ⟨9,cleanRecordTail495 key⟩
def tripletAliasRows495 (key : Nat) : GeneralDeclarativeHead320.State :=
  {spanRows494 with equations := spanRows494.equations ++
    [lowerViaOutputAlias495,lowerOrdinaryValue495 key]}
def tripletAliasProblem495 (key : Nat) : Problem :=
  (spanBuild494 (tripletAliasRows495 key)).get rfl
def tripletAliasFull495 (key : Nat) : FullProblem := liftProblem (tripletAliasProblem495 key)
def tripletAliasTable495 (key : Nat) (done : List Nat) : Table :=
  ⟨[lowerOrdinaryValue495 key,realUpperTail494,realCenterTail494],[(lowerViaOutputAlias495,77)],done⟩

def tripletCompleteAttached495 (key : Nat) (done : List Nat) :
    Attached (tripletAliasProblem495 key).state.core.current.ordinary (tripletAliasTable495 key done) := by
  refine ⟨?_,?_⟩ <;> intro row atRow
  · change row ∈ [lowerOrdinaryValue495 key,realUpperTail494,realCenterTail494] at atRow
    change row ∈ (tripletAliasRows495 key).equations
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl|rfl|rfl <;>
      simp [tripletAliasRows495,spanRows494]
  · change row ∈ [(lowerViaOutputAlias495,77)] at atRow
    cases List.mem_singleton.mp atRow
    change lowerViaOutputAlias495 ∈ (tripletAliasRows495 key).equations
    simp [tripletAliasRows495,spanRows494]

def tripletAliasReceipt495 (key : Nat) : OriginalMaskTripletWire495 :=
  ⟨⟨[⟨8,9,false⟩],9,⟨9,(pointMaskReceipt495 key).fields⟩⟩,
   ⟨[],5,⟨7,[]⟩⟩,⟨[],8,⟨6,[]⟩⟩,
   ⟨spanEscape494.ranks ++ [2],spanEscape494.palette⟩⟩

theorem all_three_modes_must_match_their_original_receipts495 :
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 [77]) (tripletAliasReceipt495 99) = true ∧
    checkOriginalMaskModeClean495 (tripletAliasFull495 99) spanClaim494 .actual
      (tripletAliasTable495 99 []) (tripletAliasReceipt495 99) = true ∧
    checkOriginalMaskModeClean495 (tripletAliasFull495 99) spanClaim494 .upper
      (tripletAliasTable495 99 []) (tripletAliasReceipt495 99) = true ∧
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 []) (tripletAliasReceipt495 99) = false ∧
    checkOriginalMaskTriplet495 (tripletAliasFull495 99) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 [77]) {(tripletAliasReceipt495 99) with
        center := (tripletAliasReceipt495 99).upper} = false ∧
    checkOriginalMaskTriplet495 (tripletAliasFull495 20) spanClaim494 spanMenuClaim494
      (tripletAliasTable495 20 [77]) (tripletAliasReceipt495 20) = false :=
  by decide +kernel

private theorem width_of_literal_int_record495 (key : Nat) :
    Subtype (record key (.base .int) .emptyRecord) .emptyRecord := by
  intro depth
  change CommonNominalFullDemand.ProducerLe Common.rowLe (.record key _ _) .emptyRecord
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs accepted
  cases rank <;> cases obs <;> simp_all [ProbeAt,ProbeStep,MaskedProbeStep]
  all_goals split <;> simp_all

def tripletAliasModel495 (key : Nat) : GeneralDeclarativeI65.I72.Model :=
  let lower := record key (.base .int) .emptyRecord
  let base := spanModel494 lower
  {base with assignment := fun n => if n = 9 then (lower,Common.rowEmpty) else base.assignment n}

theorem original_three_named_masks_have_a_fitting_model495 (key : Nat) :
    Fits (tripletAliasProblem495 key).state (tripletAliasModel495 key) := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row mem; change row ∈ ([] : List (PresenceNormalForm.Atom Nat)) at mem; cases mem
  · intro pair mem
    change pair ∈ [(0,3),(3,6),(2,5),(5,8)] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact common_record_mono _ (subtype_refl _) (width_of_literal_int_record495 key)
    · exact subtype_refl _
    · exact width_of_literal_int_record495 key
    · exact subtype_refl _
  · intro row mem
    change row ∈ (tripletAliasRows495 key).equations at mem
    simp only [tripletAliasRows495,spanRows494,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨subtype_refl _,subtype_refl _⟩
  · intro row mem; change row ∈ [] at mem; cases mem
  · intro row mem
    change row ∈ spanOrigins494 at mem
    simp only [spanOrigins494,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> rfl

theorem triplet_really_uses_names_2_5_8_and_keeps_their_three_semantic_masks495 :
    let p := tripletAliasFull495 99
    let m := tripletAliasModel495 99
    (¬ RootCycle p.old.state p.old.root) ∧
    ∃ f : AuthoredBodyFrame393 p.old.state.core p.old.root,
      f.ordinal = 1 ∧
      frameWhereKids400 f = [⟨[61,89,0],⟨7,[⟨2,5,8⟩],[]⟩⟩] ∧
      Ready (support (tripletCompleteAttached495 99 [77])) (spanWhereQuery494 p spanClaim494).demand ∧
      Fits p.old.state m ∧
      Equivalent (mask [20] (m.assignment 0).1) (m.assignment 2).1 ∧
      Equivalent (mask [20] (m.assignment 3).1) (m.assignment 5).1 ∧
      Equivalent (mask [20] (m.assignment 6).1) (m.assignment 8).1 := by
  let p := tripletAliasFull495 99
  have yes : checkOriginalMaskTriplet495 p spanClaim494 spanMenuClaim494
      (tripletAliasTable495 99 [77]) (tripletAliasReceipt495 99) = true := by decide +kernel
  obtain ⟨safe,f,_,ord,_,_,_,kids,ready,masks⟩ :=
    checked_three_backed_names_keep_one_original_where_frame495 (p := p) (a := spanClaim494)
      (c := spanMenuClaim494) (w := tripletAliasReceipt495 99) (t := tripletAliasTable495 99 [77])
      (tripletCompleteAttached495 99 [77]) yes spanArbitraryPlacement494
  have actual := original_three_named_masks_have_a_fitting_model495 99
  exact ⟨safe,f,ord,kids,ready,actual,masks _ actual .lower,masks _ actual .actual,masks _ actual .upper⟩

#print axioms check_original_mode_clean_exact495
#print axioms check_original_mask_triplet_exact495
#print axioms checked_three_backed_names_keep_one_original_where_frame495
#print axioms all_three_modes_must_match_their_original_receipts495
#print axioms original_three_named_masks_have_a_fitting_model495
#print axioms triplet_really_uses_names_2_5_8_and_keeps_their_three_semantic_masks495
end Yulang.GeneralDeclarativeI65.I72.OpenTail414.SpecX4
