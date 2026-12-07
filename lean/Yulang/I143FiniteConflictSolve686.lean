import Yulang.I143FiniteConflictCheck686

/-! Executable exhaustive inspection on an explicit finite support.
This is never the default compiler entrance and is not a termination
claim for arbitrary rows or unconstrained signed transport. -/
namespace Yulang.I143.C686.FiniteConflictSolve
open Common (Occurrence Row)
open CommonSignedChoiceSolver (Problem)
open ConflictWitness (Edge Legal)
open FiniteConflictCheck (locations in_universe rows row_mem check check_exact)

def choices : List α → List (List α)
  | [] => [[]]
  | x :: xs => choices xs ++ (choices xs).map (x :: ·)

theorem chosen_subset (L S : List α) (member : S ∈ choices L) : S ⊆ L := by
  induction L generalizing S with
  | nil =>
    have eq : S = [] := List.mem_singleton.mp member
    subst S
    intro a h
    exact h
  | cons x xs ih =>
    rcases List.mem_append.mp member with first | second
    · intro a h
      exact List.mem_cons_of_mem _ (ih S first h)
    · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp second
      intro a h
      exact (List.mem_cons.mp h).elim (fun eq => eq ▸ List.mem_cons_self)
        (fun yes => List.mem_cons_of_mem _ (ih b mb yes))

theorem filter_chosen (L : List α) (f : α → Bool) : L.filter f ∈ choices L := by
  induction L with
  | nil => exact List.mem_cons_self
  | cons a t ih =>
    cases h : f a with
    | false =>
      simpa only [List.filter_cons,h,ite_false,Bool.false_eq_true,choices] using
        (List.mem_append_left ((choices t).map (a :: ·)) ih)
    | true =>
      simpa only [List.filter_cons,h,ite_true,choices] using
        (List.mem_append_right (choices t) (List.mem_map.mpr ⟨t.filter f,ih,rfl⟩))

def solve (U : List Occurrence) (p : Problem n) (edges : List (Edge n)) :
    List (List (Fin n × Occurrence)) :=
  (choices (locations n U)).filter (check U p edges)

def supported (U : List Occurrence) (R : Fin n → Row) : Prop :=
  ∀ i o, R i o → o ∈ U

theorem sound (U : List Occurrence) (p : Problem n) (edges : List (Edge n)) (S : List (Fin n × Occurrence))
    (member : S ∈ solve U p edges) :
    p.Models (rows S) ∧ Legal edges (rows S) ∧ supported U (rows S) := by
  obtain ⟨sel,passes⟩ := List.mem_filter.mp member
  have sub := chosen_subset _ _ sel
  obtain ⟨valid,legal⟩ := (check_exact U p edges S sub).mp passes
  exact ⟨valid,legal,fun i o h => (in_universe U i o).mp (sub ((row_mem S i o).mp h))⟩

theorem complete (U : List Occurrence) (p : Problem n) (edges : List (Edge n)) (R : Fin n → Row)
    (within : supported U R) (valid : p.Models R) (legal : Legal edges R) :
    ∃ S ∈ solve U p edges, rows S = R := by
  classical
  let f : Fin n × Occurrence → Bool := fun k => decide (R k.1 k.2)
  let S := (locations n U).filter f
  have select : S ∈ choices (locations n U) := filter_chosen _ _
  have agreement : rows S = R := by
    funext i o
    apply propext
    rw [row_mem,List.mem_filter,in_universe]
    exact ⟨fun h => of_decide_eq_true h.2,fun yes => ⟨within i o yes,decide_eq_true yes⟩⟩
  refine ⟨S,List.mem_filter.mpr ⟨select,?_⟩,agreement⟩
  apply (check_exact U p edges S (chosen_subset _ _ select)).mpr
  rw [agreement]
  exact ⟨valid,legal⟩

theorem extract_exact (U : List Occurrence) (p : Problem n) (edges : List (Edge n)) (R : Fin n → Row) :
    (p.Models R ∧ Legal edges R ∧ supported U R) ↔
      ∃ S ∈ solve U p edges, rows S = R := by
  exact ⟨fun ⟨h,g,w⟩ => complete U p edges R w h g,fun ⟨S,h,e⟩ => e ▸ sound U p edges S h⟩

end Yulang.I143.C686.FiniteConflictSolve
