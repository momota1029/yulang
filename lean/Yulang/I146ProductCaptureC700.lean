import Yulang.I146BooleanWalkReadbackC700
import Yulang.I146PositivePairProbeC699

/-! Reuse the same parameterized closure traversal. An outward argument
now may build a positive product from the retained formal at exactly
the same row; arbitrary/negative compound occurrences remain excluded. -/
namespace Yulang.I146.C700.ProductCapture

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Draft Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local (correlatedArrow clipped clipped_eval correlated_arrow_eval Demand
  owned withheld noDemandMentions Fits plug clipping_fits clipping_existing_value_equiv plug_both_equiv)
open Yulang.I146.C699.Local.Higher (State)
open Yulang.I146.C699.Local.Seed.Covariant (Closer CloserPreserves closeCovariant covariant_closing_conserves
  finishLocal owned_only_closing_conserves draftWith)
open Yulang.I146.C699.Local.ClosedHigher.PairProbe (pairGuard paired_outward_ledger_weakens)
open Yulang.I146.C699.Local.Lexical (normalizeInput)
open Yulang.I145.C697.Surface (Existing checkTy)
open Yulang.I145.C697.Clamp (upper_left code_equiv)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty)

def closeProduct (slot ticket : Nat) (body : Code n) (state : State n) : Option (Code n × State n) :=
  (closeCovariant slot ticket body state).orElse (fun _ => do
    let head :: tail := state.active | none
    if head != slot then none else
      let here := owned slot state.localDemands
      let outer := state.internal.calls ++ (withheld slot state.localDemands).map Demand.call
      if outer.all (pairGuard slot) && noDemandMentions slot here && checkTy body.ty then
        return (correlatedArrow slot here body,finishLocal state slot ticket tail)
      else none)

theorem product_policy_conserves : CloserPreserves (n := n) closeProduct := by
  intro a middle after body result ticket well ran got
  have stack : middle.active = a.internal.next :: a.active := ran.active
  cases old : closeCovariant a.internal.next ticket body middle with
  | some z =>
    simp [closeProduct,old] at got
    obtain rfl := got
    exact covariant_closing_conserves _ _ _ _ _ _ well ran old
  | none =>
    simp [closeProduct,old,stack] at got
    obtain ⟨_,_,rfl⟩ := got
    exact owned_only_closing_conserves a middle ticket well ran

theorem product_lexical_close_exact (s : Nat) (ρ : Port n → Computation)
    (slot : Nat) (f : Computation) (inner outer : List (Call n)) (body : Code n)
    (localGuard : noDemandMentions slot inner = true)
    (outerGuard : outer.all (pairGuard slot) = true)
    (valid : Existing body.ty) (out : Computation) :
    (∃ x, Fits s (plug ρ slot x) x inner ∧ Fits s (plug ρ slot x) f outer ∧
      Comp.le Common.model (fnValue x (body.eval Common.model (decode s (plug ρ slot x))) rowEmpty) out)
    ↔ (∃ raw, Fits s (plug ρ slot raw) f outer ∧
      Comp.le Common.model ((correlatedArrow slot inner body).eval Common.model
        (decode s (plug ρ slot raw))) out) := by
  constructor
  · rintro ⟨x,ready,cap,result⟩
    refine ⟨x,cap,?_⟩
    rw [correlated_arrow_eval]
    have ⟨mutualValue,sameRow⟩ := clipping_existing_value_equiv s ρ slot inner x localGuard ready
    have paired := plug_both_equiv s ρ slot (clipped s ρ slot inner x) x mutualValue sameRow
    have sameBody := code_equiv _ _ paired.2 paired.1 body valid
    have rowsBack : Common.rowLe x.2 (clipped s ρ slot inner x).2 :=
      sameRow.symm ▸ Common.rowLe_refl _
    exact le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨⟨mutualValue.2,rowsBack⟩,sameBody.1,Common.rowLe_refl _⟩) result
  · rintro ⟨raw,cap,result⟩
    let narrow := clipped s ρ slot inner raw
    have sameRow : narrow.2 = raw.2 := by
      change (clipped s ρ slot inner raw).2 = _
      rw [clipped_eval s ρ slot inner localGuard]
    have smaller : Comp.le Common.model narrow raw := by
      change Comp.le Common.model (clipped s ρ slot inner raw) raw
      rw [clipped_eval s ρ slot inner localGuard]
      exact ⟨upper_left _ _,Common.rowLe_refl _⟩
    rw [correlated_arrow_eval] at result
    exact ⟨narrow,clipping_fits s ρ slot inner localGuard raw,
      paired_outward_ledger_weakens s ρ slot outer outerGuard smaller sameRow cap,result⟩

def productDraft : Program s n → Option (Draft n)
  | .ground i => (BoolLedger.constrainedDraft (.ground i)).orElse
      (fun _ => draftWith closeProduct (normalizeInput i))
  | .family i => BoolLedger.constrainedDraft (.family (s := s) i)

def productDisplay (i : Program s n) : Option (Readback (Port n)) := do
  let d ← productDraft i
  checked d.allowed d.code

theorem keeps_previous_display (i : Program s n) (r : Readback (Port n))
    (old : BoolLedger.constrainedDisplay i = some r) : productDisplay i = some r := by
  unfold BoolLedger.constrainedDisplay at old
  simp only [bind,Option.bind_eq_some_iff] at old
  obtain ⟨d,ran,shown⟩ := old
  have kept : productDraft i = some d := by
    cases i with
    | ground x => simp [productDraft,ran]
    | family x => exact ran
  simp [productDisplay,kept,shown]

end Yulang.I146.C700.ProductCapture
