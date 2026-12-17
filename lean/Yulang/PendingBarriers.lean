import Yulang.BoundarySelection

/-!
§5.4. Callback::body stores a barrier only when it occurs in the
installation scopes of some frame. The input includes the frames of
every suspended outside visibility. We reason per frame at this site,
with a fixed caller and fixed origin offer. Completeness of that history,
the provenance of the offers and subsequent restoration are separate.

Only the suspended group is shortened. The full crossing history must
still be used to transport values, and a future frame need not satisfy
the hypotheses below.
-/
namespace Yulang.PendingBarriers

open Directed
open ReturnedVisibility (Masks History window travel return_cancel)
open UnifiedInference.SignedHandler (cross back back_cross cross_back)

def pending (installed : List (List Nat)) (barriers : List Nat) : List Nat :=
  barriers.filter fun i => installed.any (fun frame => frame.contains i)

variable {installed : List (List Nat)} {caller frame barriers : List Nat}
variable {n : Nat} {Key α : Type}

/-- Count every occurrence of a relevant scope, even when hidden
frames are the only ones containing it. -/
theorem count (installed : List (List Nat)) (barriers : List Nat) (i : Nat) :
    (pending installed barriers).count i =
      if installed.any (fun f => f.contains i) then barriers.count i else 0 := by
  unfold pending
  split
  · exact List.count_filter (by assumption)
  · apply List.count_eq_zero.mpr
    exact fun h => by have := (List.mem_filter.mp h).2; contradiction

/-- Keep each surviving occurrence's payload. No agreement of masks
on repeated identifiers is needed to prove projection preservation. -/
def retain (installed : List (List Nat)) (entries : List (Nat × α)) :=
  entries.filter fun w => installed.any (fun f => f.contains w.1)

theorem retained_ids (installed : List (List Nat)) (entries : List (Nat × α)) :
    (retain installed entries).map Prod.fst = pending installed (entries.map Prod.fst) := by
  rw [pending, List.filter_map]
  rfl

theorem projected {entries : List (Nat × α)} (known : frame ∈ installed)
    (live : ∀ w ∈ entries, w.1 ∈ caller) :
    (retain installed entries).filter (fun w => !caller.contains w.1 || frame.contains w.1) =
      entries.filter (fun w => !caller.contains w.1 || frame.contains w.1) := by
  rw [retain, List.filter_filter]
  apply List.filter_congr
  intro w hw
  by_cases present : w.1 ∈ frame
  · have seen : installed.any (fun f => f.contains w.1) = true :=
      List.any_eq_true.mpr ⟨frame, known, by simpa using present⟩
    simp only [seen, Bool.and_true]
  · simp [live w hw, present]

theorem window_exact {history : History} (known : frame ∈ installed)
    (live : ∀ w ∈ history, w.1 ∈ caller) (origin : Option Bool) (offered : Bool) :
    window origin offered caller frame (retain installed history) =
      window origin offered caller frame history := by
  rw [Bool.eq_iff_iff, ReturnedVisibility.window_pending, ReturnedVisibility.window_pending]
  unfold ReturnedVisibility.pending
  rw [projected known live]

theorem signed {history : Masks Key} (known : frame ∈ installed)
    (live : ∀ w ∈ history, w.1 ∈ caller) (coord : Nat → Fin n) :
    cross (travel coord caller frame (retain installed history)) =
      cross (travel coord caller frame history) ∧
    back (travel coord caller frame (retain installed history)) =
      back (travel coord caller frame history) := by
  let short := travel coord caller frame (retain installed history)
  let full := travel coord caller frame history
  have eq : cross short = cross full := by
    funext o
    unfold short full
    rw [return_cancel, return_cancel, projected known live]
  refine ⟨eq, ?_⟩
  funext o
  calc
    _ = back full (cross full (back short o)) := (back_cross _ _).symm
    _ = _ := by rw [← eq, cross_back]

theorem label (installed : List (List Nat)) (barriers : List Nat) (tag : Nat → α) :
    (pending installed barriers).map (fun i => (i, tag i)) =
      retain installed (barriers.map fun i => (i, tag i)) := by
  rw [retain, List.filter_map]
  rfl

/-- Driver::callback supplies the liveness premise of frame_exact. -/
theorem selected_live (caller : List Nat) (windows : BoundarySelection.Windows) :
    ∀ i ∈ BoundarySelection.select caller windows, i ∈ caller := by
  intro i hi
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
  exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hw).2).1

/-- Directly on the identifier vector checked against the Rust trace.
A history may contain a scope multiple times. The frame can be current
or suspended, and origin masks may override the caller's own offer. -/
theorem frame_exact (known : frame ∈ installed) (live : ∀ i ∈ barriers, i ∈ caller)
    (coord : Nat → Fin n) (grant : Nat → Permission Key) (k : Key)
    (origin : Option Bool) (offered : Bool) :
    let short := pending installed barriers
    let history := fun ids : List Nat => ids.map fun i => (i, grant i k)
    let path := fun ids : List Nat => travel coord caller frame (ids.map fun i => (i, grant i))
    window origin offered caller frame (history short) =
      window origin offered caller frame (history barriers) ∧
    cross (path short) = cross (path barriers) ∧ back (path short) = back (path barriers) := by
  have active {β : Type} (f : Nat → β) : ∀ w ∈ barriers.map (fun i => (i, f i)), w.1 ∈ caller := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact live i hi
  dsimp only
  rw [label, label]
  exact ⟨window_exact known (active fun i => grant i k) origin offered,
    signed known (active grant) coord⟩

/-- Without caller liveness, even a frame with no installed scopes
can observe a denial. This is why the caller restriction must precede
the frame test. -/
theorem inactive_matters :
    let history : History := [(1, false)]
    window none true [] [] (retain [[]] history) ≠ window none true [] [] history := by
  decide

end Yulang.PendingBarriers
