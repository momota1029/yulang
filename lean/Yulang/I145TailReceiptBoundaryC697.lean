import Yulang.I145TailCodeObstructionC697

/-! Map the row automorphism through the actual numbered readback payload
and its name table. This relates an obstruction for CompTerm to the
implemented candidate representation, including fixed family centres. -/
namespace Yulang.I145.C697.Tail.Obstruction

open Common (rowEmpty)
open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I144
open Emitter Actual RowSymmetry

theorem decode_moves (ρ σ : Nat → Computation) (chosen : ∀ a, CompPair moved (ρ a) (σ a))
    (names : List (Name 1)) (i : Nat) :
    CompPair moved (namesDecode names unitCenter ρ i) (namesDecode names unitCenter σ i) := by
  unfold namesDecode
  split
  · exact ⟨fun _ => rfl,rfl⟩
  · rename_i key _
    cases key with
    | operation d => exact ⟨fun _ => rfl,(every_declared_head_fixed d).symm⟩
    | parameter a =>
      cases a with
      | center _ => exact ⟨fun _ => rfl,rfl⟩
      | localSlot j => exact chosen j

theorem receipt_respects_swap (c : Receipt 1) {x y : Computation} (pair : CompPair moved x y) :
    c.Up unitCenter x → c.Up unitCenter y := by
  rintro ⟨ρ,h⟩
  let σ := fun a => Classical.choose (transport_comp moved (ρ a))
  have chosen a : CompPair moved (ρ a) (σ a) := Classical.choose_spec (transport_comp moved (ρ a))
  have code := code_pair moved moved_empty moved_join _ _ (decode_moves ρ σ chosen c.names) c.result.code
  exact ⟨σ,(comp_sub_pair moved moved_twice moved_le code pair).mpr h⟩

theorem raw_result_not_covered_by_sound_receipt (c : Receipt 1)
    (sound : ∀ out, c.Up unitCenter out → C690.Interface.Typed selected unitCenter out) :
    ¬ c.Up unitCenter (target (Tail.singleton left) rowEmpty) :=
  fun h => denied_right (sound _ (receipt_respects_swap c target_pair h))

theorem no_exact_family_of_numbered_receipts (codes : ι → Receipt 1) :
    ¬ ∀ out, C690.Interface.Typed selected unitCenter out ↔ ∃ i, (codes i).Up unitCenter out := by
  intro result
  obtain ⟨i,hit⟩ := (result _).mp accepted_left
  exact raw_result_not_covered_by_sound_receipt (codes i) (fun t h => (result t).mpr ⟨i,h⟩) hit

end Yulang.I145.C697.Tail.Obstruction
