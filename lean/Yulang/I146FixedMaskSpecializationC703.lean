import Yulang.I146OrdinaryMaskSpecializationC703

/-! The fixed/formal closer is a conservative extension for every
ledger the earlier formal closer could read, after exactly the
public checker's existing normalization. This is an internal
consolidation law, not a frozen new inference entry. -/
namespace Yulang.I146.C703.Masks

open Core.PresenceGeneration (CompTerm)
open Yulang.I145.C696.Readback (cleanCode traversalNames)
open Yulang.I145.C697.Surface (Checked)
open Yulang.I146.C698.Shared (Name Readback checked)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (flatten group Group)

theorem the_fixed_closer_preserves_normalized_ordinary_mask_code
    (nd : Node n) (st : Build n) (code : CompTerm (Name (Port n)))
    (found : Masks.close nd st = some code) :
    ∃ ext, Fixed.close nd st = some ext ∧ cleanCode ext = cleanCode code := by
  unfold Masks.close at found
  cases scanned : collect (flatten nd.effects) with
  | none => simp [scanned] at found
  | some xs =>
    simp only [scanned,bind,Option.bind_some] at found
    split at found
    · rename_i allowed
      cases ids : st.calls with
      | nil => simp [ids] at found
      | cons f fs =>
        simp only [ids] at found
        obtain rfl := Option.some.inj found.symm
        have parts : Fixed.partition (flatten nd.effects) = (xs,[]) := by
          rw [collection_keeps_exactly_the_actual_flat_pieces _ _ scanned,
            Fixed.partitioning_a_list_of_formal_pieces_only_returns_formal_rows]
        refine ⟨Fixed.completeCode xs .empty f fs nd.value,?_ ,rfl⟩
        simp [Fixed.close,parts,Yulang.I146.C698.Shared.IR.renderPieces,allowed,ids]
    · cases found

theorem publishing_same_normal_form_has_the_same_display_and_port_order
    [DecidableEq α] (keys : List Nat) (a b : CompTerm (Name α))
    (normal : cleanCode a = cleanCode b) :
    (checked keys a).map (fun r => (r.display,r.order)) =
      (checked keys b).map (fun r => (r.display,r.order)) := by
  have display : Yulang.I145.C697.Surface.checked a = Yulang.I145.C697.Surface.checked b := by
    let finish (c : CompTerm (Name α)) : Option Checked :=
      let x := Yulang.I145.C696.Readback.numbered c
      if h : Yulang.I145.C697.Surface.checkTy x.ty = true then
        some ⟨x,(Yulang.I145.C697.Surface.check_exact _).mp h⟩ else none
    exact congrArg finish normal
  unfold checked
  rw [display,normal]
  cases Yulang.I145.C697.Surface.checked b with
  | none => rfl
  | some view =>
    simp only [bind,Option.bind_some]
    split <;> rfl

theorem one_fixed_and_formal_closer_can_preserve_an_old_grouped_public_view
    (node : Node n) (st : Build n) (solution : Group (Port n))
    (grouped : group node.effects = some solution)
    (old : CompTerm (Name (Port n))) (legacy : Yulang.I146.C698.Shared.Assembly.close node st = some old) :
    ∃ draft, Fixed.close node st = some draft ∧
      (checked st.permits draft).map (fun r => (r.display,r.order)) =
        (checked st.permits old).map (fun r => (r.display,r.order)) := by
  have stage := (the_new_closer_returns_the_identical_code_on_all_old_grouped_ledgers node st solution grouped).trans legacy
  obtain ⟨code,closed,normal⟩ := the_fixed_closer_preserves_normalized_ordinary_mask_code node st old stage
  exact ⟨code,closed,publishing_same_normal_form_has_the_same_display_and_port_order st.permits _ _ normal⟩

end Yulang.I146.C703.Masks
