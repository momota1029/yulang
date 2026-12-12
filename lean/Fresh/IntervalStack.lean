import Fresh.IntervalPolicy

/-!
An indexed worklist for the interval closure. The head of todo is the
top of the stack. Record a non-reflexive edge on its first enqueue.
Count all attempts, including duplicates and reflexive edges.
-/
namespace Fresh.Interval.Indexed
open Refine

structure Stack where
  mark : Edge → Bool
  todo : Constraints
  trials : Nat

def Stack.offer (s : Stack) (e : Edge) : Stack :=
  if e.1 = e.2 ∨ s.mark e = true then {s with trials := s.trials + 1}
  else ⟨fun f => if f = e then true else s.mark f,e::s.todo,s.trials + 1⟩

def Stack.feed (s : Stack) (es : Constraints) := es.foldl Stack.offer s

def Stack.Has (s : Stack) (e : Edge) := e.1 = e.2 ∨ s.mark e = true

structure Packed (g : Constraints) (s : Stack) : Prop where
  unique : s.todo.Nodup
  fresh : ∀ e ∈ s.todo, e ∉ g ∧ e.1 ≠ e.2
  exactMark : ∀ e, s.mark e = true ↔ e ∈ s.todo ∨ e ∈ g

variable {g : Constraints} {s : Stack} {e : Edge} {rest : Constraints}

theorem Packed.pop (v : Packed g s) (top : s.todo = e::rest) :
    Packed (e::g) {s with todo := rest} := by
  have nd := v.unique
  rw [top,List.nodup_cons] at nd
  refine ⟨nd.2,?_,?_⟩
  · intro f h
    obtain ⟨miss,ne⟩ := v.fresh _ (top ▸ List.mem_cons_of_mem e h)
    refine ⟨?_,ne⟩
    rintro m
    rcases List.mem_cons.mp m with rfl | old
    · exact nd.1 h
    · exact miss old
  · intro f
    simp only [v.exactMark,top,List.mem_cons,or_assoc,or_left_comm]

theorem Packed.offer (v : Packed g s) (e : Edge) : Packed g (s.offer e) := by
  unfold Stack.offer
  split
  · exact ⟨v.unique,v.fresh,v.exactMark⟩
  next fresh =>
    have miss := mt (v.exactMark e).mpr (fun h => fresh (.inr h))
    refine ⟨List.nodup_cons.mpr ⟨fun h => miss (.inl h),v.unique⟩,?_,?_⟩
    · intro f m
      rcases List.mem_cons.mp m with rfl | old
      · exact ⟨fun h => miss (.inr h),fun eq => fresh (.inl eq)⟩
      · exact v.fresh _ old
    · intro f
      by_cases eq : f = e <;> simp [eq,v.exactMark]

theorem Packed.feed (v : Packed g s) (es : Constraints) : Packed g (s.feed es) := by
  induction es generalizing s with
  | nil => exact v
  | cons e es ih => exact ih (v.offer e)

theorem Stack.has_feed (s : Stack) (es : Constraints) (f : Edge) :
    (s.feed es).Has f ↔ s.Has f ∨ f ∈ es := by
  induction es generalizing s with
  | nil => simp [feed]
  | cons e es ih =>
    change ((s.offer e).feed es).Has f ↔ _
    rw [ih,List.mem_cons,← or_assoc]
    apply or_congr_left
    by_cases eq : f = e
    · subst f
      unfold offer
      split
      next h => exact iff_of_true h (.inr rfl)
      · simp [Has]
    · unfold offer
      split <;> simp [Has,eq]

theorem Stack.trials_feed (s : Stack) (es : Constraints) :
    (s.feed es).trials = s.trials + es.length := by
  induction es generalizing s with
  | nil => simp [feed]
  | cons e es ih =>
    change ((s.offer e).feed es).trials = _
    rw [ih,List.length_cons]
    unfold offer
    split <;> simp only <;> omega

end Fresh.Interval.Indexed
