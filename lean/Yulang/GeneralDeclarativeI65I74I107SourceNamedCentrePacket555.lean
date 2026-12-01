import Yulang.GeneralDeclarativeI65I74I107PairedSourceCentreRead555
import Yulang.GeneralDeclarativeI65I74I107RawOrdinaryChain555

namespace Yulang.I107FixedGoals550

open GeneralDeclarativeI65 (State Request Model Fits)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)

def allReferToOneCentre555 {n : Nat} (_ : Fin n) : Fin 1 := 0

def checkNamedSourceCentreAndWindows555 {n : Nat}
    (s : State) (q : Request) (d : Declaration) (j : Nat) (left right : List Nat)
    (cap : Nat → Capture) (lib : G20OrdinarySupply)
    (ws : WindowsBySlot554 n) (recs : CentreEndpointReceipts554 ws) : Bool :=
  match readPairedSourceCentre555 s q d j left right with
  | none => false
  | some (binder,centre) =>
    decide ((cap binder).center = centre) &&
      checkPinnedSourceCentres554 s lib allReferToOneCentre555 (fun _ => centre) ws recs

theorem passing_the_combined_check_links_the_recorded_variable_to_raw_paths_and_fit555
    {n : Nat} (s : State) (q : Request) (d : Declaration) (j : Nat) (left right : List Nat)
    (cap : Nat → Capture) (lib : G20OrdinarySupply)
    (ws : WindowsBySlot554 n) (recs : CentreEndpointReceipts554 ws)
    (ok : checkNamedSourceCentreAndWindows555 s q d j left right cap lib ws recs = true) :
    ∃ binder, IsPairedRawCentre555 s q d j left right binder (cap binder).center ∧
      ∀ m : Model, Fits s m →
        FitsLinkedSourceCentres554 m.assignment allReferToOneCentre555 ws (fun _ => .var (cap binder).center) := by
  cases got : readPairedSourceCentre555 s q d j left right with
  | none => simp [checkNamedSourceCentreAndWindows555,got] at ok
  | some pair =>
    obtain ⟨binder,centre⟩ := pair
    have check : (decide ((cap binder).center = centre) &&
      checkPinnedSourceCentres554 s lib allReferToOneCentre555 (fun _ => centre) ws recs) = true := by
      simpa [checkNamedSourceCentreAndWindows555,got] using ok
    obtain ⟨readID,certified⟩ := Bool.and_eq_true_iff.mp check
    have equal : (cap binder).center = centre := of_decide_eq_true readID
    refine ⟨binder,?_,?_⟩
    · rw [equal]
      exact (paired_source_read_matches_the_actual_binder_and_the_shared_raw_child555 _ _ _ _ _ _ _ _).mp got
    · intro m fit
      simp only [equal]
      exact accepted_pinned_receipts_show_that_the_original_centre_variable_itself_fits554
        s lib allReferToOneCentre555 (fun _ => centre) ws recs certified m fit

namespace OriginalCapture35Fixture555
open Yulang.G20OriginalEnd534.ActualRawThree
open OriginalSlotOrder554 (orderedWindowSlots554 orientedIndex554)

def original35ChainReceipts555 : CentreEndpointReceipts554 orderedWindowSlots554 :=
  fun k i => if orientedIndex554 k i = 0 then ([10],[11]) else ([6,10],[11,9])

def badlyOrdered35ChainReceipts555 : CentreEndpointReceipts554 orderedWindowSlots554 :=
  fun k i => if orientedIndex554 k i = 0 then ([10],[11]) else ([10,6],[9,11])

theorem original35_has_both_physical_source_paths_and_actual_transitive_leaf_receipts555 :
    checkNamedSourceCentreAndWindows555 s root decl 0 [0,1,2] [3,4,5] (fun _ => gap)
      ordinaryChainSupply555 orderedWindowSlots554 original35ChainReceipts555 = true ∧
    checkNamedSourceCentreAndWindows555 s root decl 0 [0,1,2] [3,4,5] copyAt31_555
      ordinaryChainSupply555 orderedWindowSlots554 OriginalCentreWitness554.sameCentre31Receipts554 = false ∧
    checkNamedSourceCentreAndWindows555 s root decl 0 [0,1,2] [3,4,5] (fun _ => gap)
      ordinaryChainSupply555 orderedWindowSlots554 badlyOrdered35ChainReceipts555 = false := by
  decide +kernel

theorem the_named_source_checker_supports_variable35_in_both_original_orders_in_every_fit555 :
    ∀ m : Model, Fits s m →
      FitsLinkedSourceCentres554 m.assignment allReferToOneCentre555 orderedWindowSlots554 (fun _ => .var 35) := by
  obtain ⟨_,_,leaf⟩ := passing_the_combined_check_links_the_recorded_variable_to_raw_paths_and_fit555
    s root decl 0 [0,1,2] [3,4,5] (fun _ => gap) ordinaryChainSupply555
    orderedWindowSlots554 original35ChainReceipts555
    original35_has_both_physical_source_paths_and_actual_transitive_leaf_receipts555.1
  exact leaf

end OriginalCapture35Fixture555
end Yulang.I107FixedGoals550
