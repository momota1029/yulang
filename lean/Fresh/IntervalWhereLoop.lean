import Fresh.IntervalWhereTable

/-!
Produce an actual infinite branch by always choosing the first
diverging child. No axiom of choice or eventual repetition of entire
goals is involved.
-/
namespace Fresh.Interval.Where.Stack

def loops (s : System) (g : Goal) := (run s g).isNone

def follow (s : System) (g : Goal) : Goal :=
  ((s.next g).find? (loops s)).getD g

def trace (s : System) (g : Goal) : Nat → Goal
  | 0 => g
  | n+1 => follow s (trace s g n)

variable {s : System} {g : Goal}

theorem stops (s g) : loops s g = false ↔ Done s g := by
  rw [← done_exact,loops]
  cases run s g <;> simp

private theorem step (h : ∀ b ∈ s.next g, Done s b) : Done s g := by
  obtain ⟨q,_|⟨a,w⟩⟩ := g
  · exact ⟨1,trivial⟩
  · exact Ends.step (fun b m => h _ (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem follow_exact (h : loops s g = true) :
    follow s g ∈ s.next g ∧ loops s (follow s g) = true := by
  unfold follow
  cases e : (s.next g).find? (loops s) with
  | some b => exact ⟨List.mem_of_find?_eq_some e,List.find?_some e⟩
  | none =>
    have done := step (s := s) (g := g) (fun b m =>
      (stops _ _).mp (Bool.eq_false_iff.mpr (List.find?_eq_none.mp e b m)))
    rw [(stops _ _).mpr done] at h
    contradiction

theorem trace_step (h : loops s g = true) (n) :
    trace s g (n+1) ∈ s.next (trace s g n) := by
  have div : loops s (trace s g n) = true := by
    induction n with
    | zero => exact h
    | succ n ih => exact (follow_exact ih).2
  exact (follow_exact div).1

theorem Done.finite (done : Done s g) : ¬ Infinite s g := by
  obtain ⟨n,h⟩ := done
  induction n generalizing g with
  | zero => contradiction
  | succ n ih =>
    rintro ⟨path,rfl,edges⟩
    have child : Within s (fun _ => True) n (path 1) := by
      have e := edges 0
      cases eq : path 0 with
      | mk q word =>
        rw [eq] at h e
        cases word with
        | nil => contradiction
        | cons a tail =>
          obtain ⟨b,m,eq'⟩ := List.mem_map.mp e
          exact eq' ▸ h b m
    exact ih child ⟨fun i => path (i+1),rfl,fun i => edges (i+1)⟩

theorem loops_exact (s g) : loops s g = true ↔ Infinite s g := by
  constructor
  · exact fun h => ⟨trace s g,rfl,trace_step h⟩
  · intro inf
    cases h : loops s g with
    | true => rfl
    | false => exact False.elim (((stops _ _).mp h).finite inf)

theorem dichotomy (s g) : Done s g ↔ ¬ Infinite s g := by
  rw [← stops,← loops_exact]
  exact Bool.eq_false_iff

end Fresh.Interval.Where.Stack
