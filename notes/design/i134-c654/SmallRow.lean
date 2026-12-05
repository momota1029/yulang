import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Observer654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

set_option maxRecDepth 22000
set_option cbv.maxSteps 5000000
set_option maxHeartbeats 24000000
attribute [local cbv_eval] String.contains_char_eq

namespace C654SmallRow

def files : List OriginalFile :=
  [⟨"entry.yu",(include_str "fixtures/row-small-entry.yu").toUTF8⟩,
   ⟨"h.yu",(include_str "fixtures/row-small-child.yu").toUTF8⟩]

def q : OriginalOccurrence := ⟨"entry.yu",6⟩

def observed (p : InputRead) : Bool :=
  match p.loaded with
  | [h] =>
    p.argument.body.lower == ["e"] &&
    p.argument.argumentSite.path == "entry.yu" &&
    h.binderSite.path == "h.yu" &&
    (rosterFlows p).contains (.argument p.argument.argumentSite,.head h.headerSite) &&
    !(rosterFlows p).contains (.head h.headerSite,.argument p.argument.argumentSite)
  | _ => false

theorem actual_positive_row_computes :
    (guardedInput files q).any observed = true := by
  cbv

theorem actual_positive_row_applies_written_bridge :
    ∃ p, SourceIngress files q p ∧ observed p = true ∧
      (∀ u v, (u,v) ∈ rosterFlows p ↔
        AuthoredFlow p u v ∧
          (∃ a : String, WindowInOriginal files a.toUTF8 (RowKeySite u)) ∧
          (∃ b : String, WindowInOriginal files b.toUTF8 (RowKeySite v))) ∧
      (∀ rows, SourceRosterRows p rows ↔
        rows (.seed p.argument.callbackSite) = p.argument.body.seed ∧
        GlobalModel (rosterFlows p) rows) := by
  cases call : guardedInput files q with
  | none =>
    have found := actual_positive_row_computes
    simp [call] at found
  | some p =>
    have found := actual_positive_row_computes
    rw [call] at found
    have origin := (source_ingress_exact _ _ _).mp call
    exact ⟨p,origin,found,generated_row_edges_have_original_direction_and_bytes origin,
      roster_model_exact p⟩

#print axioms actual_positive_row_applies_written_bridge

end C654SmallRow
