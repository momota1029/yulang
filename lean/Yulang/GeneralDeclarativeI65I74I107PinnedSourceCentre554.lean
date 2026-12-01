import Yulang.GeneralDeclarativeI65I74I107SourceCentreGroups554
import Yulang.GeneralDeclarativeI65I74I107MultipleValueSlots554

namespace Yulang.I107FixedGoals550

open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeI65 (State Model Fits)
open CommonRecursiveNominalIntervals (Obligation)
open GeneralDeclarativeWitnessFullIntervals357 (context_derives_ordinary_exact)

abbrev CentreEndpointReceipts554 {n : Nat} (ws : WindowsBySlot554 n) :=
  (k : Fin n) → Fin (ws k).length → List Nat × List Nat

def ordinaryLeObligation554 (lo hi : TyTerm Nat) : Obligation Nat :=
  .value (.ordinary lo) (.ordinary hi)

def checkPinnedSourceCentres554 {n p : Nat} (s : State) (lib : G20OrdinarySupply)
    (keys : Fin n → Fin p) (identity : Fin p → Nat)
    (ws : WindowsBySlot554 n) (recs : CentreEndpointReceipts554 ws) : Bool :=
  (List.finRange n).all fun k => (List.finRange (ws k).length).all fun i =>
    let centre := TyTerm.var (identity (keys k))
    let w := kthWindow553 (ws k) i
    lib.test s (ordinaryLeObligation554 w.1 centre) (recs k i).1 &&
      lib.test s (ordinaryLeObligation554 centre w.2) (recs k i).2

theorem pinned_source_checker_requires_both_original_centre_endpoint_receipts554
    {n p : Nat} (s : State) (lib : G20OrdinarySupply)
    (keys : Fin n → Fin p) (identity : Fin p → Nat)
    (ws : WindowsBySlot554 n) (recs : CentreEndpointReceipts554 ws) :
    checkPinnedSourceCentres554 s lib keys identity ws recs = true ↔
      ∀ k i,
        let centre := TyTerm.var (identity (keys k))
        let w := kthWindow553 (ws k) i
        lib.leaf s (ordinaryLeObligation554 w.1 centre) (recs k i).1 ∧
          lib.leaf s (ordinaryLeObligation554 centre w.2) (recs k i).2 := by
  unfold checkPinnedSourceCentres554
  constructor
  · intro ok k i
    have both := Bool.and_eq_true_iff.mp (List.all_eq_true.mp
      (List.all_eq_true.mp ok k (List.mem_finRange k)) i (List.mem_finRange i))
    exact ⟨(lib.exact _ _ _).mp both.1,(lib.exact _ _ _).mp both.2⟩
  · intro atEach
    exact List.all_eq_true.mpr (fun k _ =>
      List.all_eq_true.mpr (fun i _ =>
        Bool.and_eq_true_iff.mpr ⟨(lib.exact _ _ _).mpr (atEach k i).1,(lib.exact _ _ _).mpr (atEach k i).2⟩))

theorem accepted_pinned_receipts_show_that_the_original_centre_variable_itself_fits554
    {n p : Nat} (s : State) (lib : G20OrdinarySupply)
    (keys : Fin n → Fin p) (identity : Fin p → Nat)
    (ws : WindowsBySlot554 n) (recs : CentreEndpointReceipts554 ws)
    (ok : checkPinnedSourceCentres554 s lib keys identity ws recs = true)
    (m : Model) (fit : Fits s m) :
    FitsLinkedSourceCentres554 m.assignment keys ws (fun j => .var (identity j)) := by
  intro k w wIn
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp wIn
  let idx : Fin (ws k).length := ⟨i,hi⟩
  let centre : TyTerm Nat := .var (identity (keys k))
  let bound := kthWindow553 (ws k) idx
  have atLeaf := (pinned_source_checker_requires_both_original_centre_endpoint_receipts554 s lib keys identity ws recs).mp ok k idx
  have down := (context_derives_ordinary_exact _ _ true _ _).mp
    (lib.valueMeaning s bound.1 centre (recs k idx).1 atLeaf.1 m fit true)
  have up := (context_derives_ordinary_exact _ _ true _ _).mp
    (lib.valueMeaning s centre bound.2 (recs k idx).2 atLeaf.2 m fit true)
  have orig : bound = w := by simpa only [bound,kthWindow553,idx] using eq
  change OccupiesOrdinarySpan552 m.assignment w.1 w.2 centre
  rw [← orig]
  exact ⟨down,up⟩

end Yulang.I107FixedGoals550
