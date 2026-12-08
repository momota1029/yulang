import Yulang.I146FamilySendSourceC701

namespace Yulang.I146.C701.Send

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C687
open Yulang.I145.C697.Emitter.FiniteAdapter (packet RawRead)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft Centers simpleDraft selectedDraft)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I145.C697.Arrow (arrow_le fnValue)
open Yulang.I145.C697.Clamp (upper_right clamp_fixed)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Common (rowEmpty rowLe_refl subtype_refl)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def publicSend (p : Sites table) : Draft n :=
  let center := Core.PresenceGeneration.TyTerm.var (Name.param (Port.center p.ref.center))
  ⟨[],.pure (.arrow (.inter (.var (.param (.site 0))) center)
    .empty center (.var (.operation p.ref.declaration)))⟩

theorem actual_visited_send_closes (p : Sites table) :
    ∃ ledger : RawRead n,
      Yulang.I145.C697.Emitter.FiniteAdapter.run table p.input.ast = some ledger ∧
      simpleDraft ledger = some (publicSend p) := by
  let original := packet 1 (visited p)
  let ledger : RawRead n :=
    ⟨1,visited p,Yulang.I145.C697.Heads.transformed Yulang.I145.C697.Heads.empty original⟩
  refine ⟨ledger,?_,?_⟩
  · rw [Yulang.I145.C697.Emitter.FiniteAdapter.run,actual_linear_send_visit]
    rfl
  · rfl

theorem public_send_evaluation (p : Sites table) (v : Fin n → Common.Ty)
    (ρ : Port n → Computation) (fit : Centers v ρ) :
    (publicSend p).code.eval Common.model (decode 1 ρ) =
      fnValue (pure (.inter (ρ (.site 0)).1 (v p.ref.center)))
        (FixedSend.requested p.ref.declaration (v p.ref.center)) rowEmpty := by
  change fnValue (pure (.inter (ρ (.site 0)).1 (ρ (.center p.ref.center)).1))
    (FixedSend.requested p.ref.declaration (ρ (.center p.ref.center)).1) rowEmpty = _
  rw [fit]

theorem written_send_is_above_minimum (p : Sites table) (v : Fin n → Common.Ty)
    (ρ : Port n → Computation) (fit : Centers v ρ) :
    Comp.le Common.model (FixedSend.minimum p.ref.declaration (v p.ref.center))
      ((publicSend p).code.eval Common.model (decode 1 ρ)) := by
  rw [public_send_evaluation p v ρ fit]
  exact (arrow_le _ _ _ _ _ _).mpr
    ⟨⟨upper_right _ _,rowLe_refl _⟩,comp_refl _,rowLe_refl _⟩

def chosenValuation (p : Sites table) (v : Fin n → Common.Ty) : Port n → Computation :=
  putCenters v (fun _ => pure (v p.ref.center))

theorem one_assignment_recovers_the_minimum (p : Sites table) (v : Fin n → Common.Ty) :
    Comp.le Common.model ((publicSend p).code.eval Common.model (decode 1 (chosenValuation p v)))
      (FixedSend.minimum p.ref.declaration (v p.ref.center)) := by
  have fit : Centers v (chosenValuation p v) := centers_restored _ _
  rw [public_send_evaluation p v _ fit]
  refine (arrow_le _ _ _ _ _ _).mpr ⟨⟨?_,rowLe_refl _⟩,comp_refl _,rowLe_refl _⟩
  exact (clamp_fixed (subtype_refl _)).2

theorem all_source_sends_are_checked (p : Sites table) : FamilyExact p.input := by
  obtain ⟨ledger,run,selected⟩ := actual_visited_send_closes p
  have emit : selectedDraft table p.input.ast = some (publicSend p) := by
    simp [selectedDraft,Yulang.I146.C698.Shared.Assembly.ordinaryDraft,run,selected]
  have admissible : Yulang.I145.C697.Surface.Existing (publicSend p).code.ty :=
    .arrow _ _ (.inter (.var _) (.var _)) (.var _)
  obtain ⟨r,h⟩ := Yulang.I146.C700.ReadbackTotal.checked_total_given_surface [] _ admissible (by
    intro k impossible
    simp [publicSend,CompTerm.pure,Yulang.I145.C696.Readback.codeSlots,
      Yulang.I145.C696.Readback.typeSlots,Yulang.I145.C696.Readback.rowSlots] at impossible)
  refine ⟨r,?_,fun v out => (independent_send_minimum p v out).trans ?_⟩
  · change (selectedDraft table p.input.ast).bind (fun d => checked d.allowed d.code) = some r
    rw [emit]
    exact h
  · have now := (checked_contract _ _ _ h).2.2
    constructor
    · intro above
      have fit : Centers v (chosenValuation p v) := centers_restored _ _
      exact ⟨chosenValuation p v,fit,(now 1 _ out).mpr
        (le_trans _ _ _ (one_assignment_recovers_the_minimum p v) above)⟩
    · rintro ⟨ρ,fit,up⟩
      exact le_trans _ _ _ (written_send_is_above_minimum p v ρ fit) ((now 1 ρ out).mp up)

def alignmentTest (i : SymbolicEntry.Input n) : Bool := (SymbolicEntry.discover i).isSome

theorem aligned_test_has_exact_checked_readback (i : SymbolicEntry.Input n)
    (covered : alignmentTest i = true) : FamilyExact i := by
  obtain ⟨a,cert⟩ := Option.isSome_iff_exists.mp covered
  obtain ⟨same,_,found,hit⟩ := (SymbolicEntry.discover_exact i a).mp cert
  let p : Sites i.table := ⟨a.sites.request,a.sites.handler,a.active,found,hit⟩
  have e : p.input = i := by
    cases i
    simp only [Sites.input,p,SymbolicEntry.Input.mk.injEq,true_and]
    exact same.symm
  exact e ▸ all_source_sends_are_checked p

def alignedCertificate : Yulang.I146.C701.FamilyData.Certificate :=
  ⟨alignmentTest,aligned_test_has_exact_checked_readback⟩

end Yulang.I146.C701.Send
