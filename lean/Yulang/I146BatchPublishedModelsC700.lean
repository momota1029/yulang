import Yulang.I146BatchModelBridgeC700
import Yulang.I146BatchLookaheadC700
import Yulang.I146C700Conformance

/-! The finite stream's materialized shape has a total public checker
and represents every result. The stream theorem starts at the
validated lexical handoff; concrete complete runs compare that
materialization against the actual entry's bytes. -/
namespace Yulang.I146.C700.Batch

open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Higher (demand)
open Yulang.I146.C700.ReadbackTotal
open Yulang.I145.C696.Readback (rowSlots typeSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C699.Local (closeWithValue)
open Yulang.I146.C699.Local.Monomorphic.Run (draftWith)
open Yulang.I143.C689.CapturedBatch (input key)

theorem slot_clear (j : Nat) : NamesClear ([nslot j] : List (Name (Port 1))) :=
  fun _ m => by cases List.mem_singleton.mp m

theorem root_clear : NamesClear ([rootName] : List (Name (Port 1))) :=
  fun _ m => by cases List.mem_singleton.mp m

theorem op_clear (k : Nat) : NamesClear ([.operation k] : List (Name (Port 1))) :=
  fun _ m => by cases List.mem_singleton.mp m

theorem use_clear (b : Bool) (j : Nat) : NamesClear (typeSlots (useCode b j).ty) := by
  exact clear_append (clear_append (clear_append (slot_clear j) (slot_clear j))
      (clear_append (slot_clear (j+1)) clear_nil))
    (clear_append (clear_append root_clear (slot_clear (j+1))) (clear_append (op_clear (key b)) clear_nil))

theorem use_existing (b : Bool) (j : Nat) : Existing (useCode b j).ty :=
  .arrow _ _ (.var _) (.pair (.var _) (.base _))

theorem tuple_clear (uses : List Bool) (j : Nat) : NamesClear (typeSlots (tupleCode uses j).ty) := by
  induction uses generalizing j with
  | nil => exact clear_nil
  | cons b tail ih => exact clear_append (use_clear b j) (ih _)

theorem tuple_existing (uses : List Bool) (j : Nat) : Existing (tupleCode uses j).ty := by
  induction uses generalizing j with
  | nil => exact .base _
  | cons b tail ih => exact .pair (use_existing b j) (ih _)

theorem demands_clear (uses : List Bool) (j : Nat) :
    NamesClear (typeSlots ((callStream uses j).foldr (fun c r => .inter (demand c) r) .top)) := by
  induction uses generalizing j with
  | nil => exact clear_nil
  | cons b tail ih =>
    exact clear_append (clear_append (clear_append (clear_append clear_nil clear_nil) (slot_clear _)) (slot_clear _)) (ih _)

theorem demands_existing (uses : List Bool) (j : Nat) :
    Existing ((callStream uses j).foldr (fun c r => .inter (demand c) r) .top) := by
  induction uses generalizing j with
  | nil => exact .top
  | cons b tail ih => exact .inter (.arrow _ _ (.base _) (.var _)) (ih _)

theorem materialized_checked_at_every_length (uses : List Bool) :
    ∃ r : Readback (Port 1), checked [] (materialized uses).code = some r := by
  have clear : CodeClear (materialized uses).code :=
    clear_pure (clear_append (clear_append (clear_append (demands_clear _ _) root_clear) (tuple_clear _ _)) clear_nil)
  exact checked_total_given_surface [] _ (.arrow _ _ (demands_existing _ _) (tuple_existing _ _))
    (fun k seen => False.elim (clear_code_names _ clear k seen))

theorem materialized_exact_checked (b : Bool) (bs : List Bool) :
    ∃ r : Readback (Port 1), checked [] (materialized (b::bs)).code = some r ∧
      ∀ out, Declarative (input (b::bs)) out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,valid⟩ := materialized_checked_at_every_length (b::bs)
  have every := (checked_contract _ _ _ valid).2.2
  refine ⟨r,valid,fun out => (Proof.arbitrary_finite_batch_all_models b bs out).trans ?_⟩
  exact ⟨fun ⟨ρ,h⟩ => ⟨ρ,(every 1 ρ out).mpr h⟩,fun ⟨ρ,h⟩ => ⟨ρ,(every 1 ρ out).mp h⟩⟩

set_option maxHeartbeats 7000000 in
theorem six_actual_expansions_match :
    draftWith closeWithValue (input [false,true,false,false,true,true]) =
      some (materialized [false,true,false,false,true,true]) := rfl

theorem six_actual_checked_models :
    ∃ r : Readback (Port 1),
      (do let d ← draftWith closeWithValue (input [false,true,false,false,true,true])
          checked d.allowed d.code) = some r ∧
      ∀ out, Declarative (input [false,true,false,false,true,true]) out ↔ ∃ ρ, r.Up 1 ρ out := by
  obtain ⟨r,shot,all⟩ := materialized_exact_checked false [true,false,false,true,true]
  exact ⟨r,by rw [six_actual_expansions_match]; exact shot,all⟩

end Yulang.I146.C700.Batch
