import Fresh.IntervalWhereWalk

/-!
Only frames being expanded *above the same unexamined suffix* are
removed. Once a prefix has returned, that frame is available again.
There is no bound on the length of the input or the expanded word.
-/
namespace Fresh.Interval.Where.Stack

private def remove (xs : List Frame) (f : Frame) := xs.filter fun x => decide (x ≠ f)

private theorem shorter {f xs} (m : f ∈ xs) : (remove xs f).length < xs.length := by
  unfold remove
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases eq : x = f
    · simp only [eq,List.filter_cons,ne_eq,not_true_eq_false,decide_false,
        Bool.false_eq_true,↓reduceIte,List.length_cons]
      exact Nat.lt_succ_of_le List.filter_sublist.length_le
    · have e := (List.mem_cons.mp m).resolve_left (Ne.symm eq)
      rw [List.filter_cons,ite_eq_left (decide_eq_true eq)]
      exact Nat.succ_lt_succ (ih e)

def table (s : System) (remaining : List Frame) (f : Frame) : Option (List Nat) :=
  if f ∈ s.heads then
    if _h : f ∈ remaining then
      gather (visit (table s (remove remaining f))) (s.rules f)
    else none
  else some []
termination_by remaining.length
decreasing_by exact shorter _h

def run (s : System) (g : Goal) := visit (table s s.heads) g

variable {s : System} {remaining : List Frame} {f : Frame} {n : Nat} {P : Nat → Prop}

theorem single_exact (s P f) :
    Ends s P (single f) ↔ ∀ b ∈ s.rules f, Ends s P b := by
  have same (b : Goal) : extend [] b = b := by simp [extend]
  constructor
  · rintro ⟨_|n,h⟩
    · contradiction
    · intro b m
      exact ⟨n,by rw [← same b]; exact h b m⟩
  · intro all
    exact Ends.step (fun b m => by rw [same]; exact all b m)

theorem table_sound {remaining f P} (h : Pass (table s remaining f) P) : Ends s P (single f) := by
  rw [table] at h
  apply (single_exact _ _ _).mpr
  split at h
  · split at h
    · rename_i mem
      intro b m
      apply visit_sound _ ((gather_exact _ _ _).mp h b m)
      exact fun x Q pass => table_sound pass
    · simp [Pass] at h
  · rename_i no
    simp [System.rules,no]
termination_by remaining.length
decreasing_by apply shorter; assumption

def Available (s : System) (remaining : List Frame) (n : Nat) :=
  ∀ f ∈ s.heads, Within s (fun _ => True) n (single f) → f ∈ remaining

theorem table_complete {remaining n f P} (avail : Available s remaining n) (h : Within s P n (single f)) :
    Pass (table s remaining f) P := by
  rw [table]
  split
  · rename_i head
    have mem := avail f head (h.mono (Nat.le_refl _) (fun _ _ => trivial))
    rw [dite_eq_left mem,gather_exact]
    obtain ⟨k,lt,tight,notYet⟩ := h.tight
    have next : Available s (remove remaining f) k := by
      intro j seen done
      have ne : j ≠ f := by rintro rfl; exact notYet done
      exact List.mem_filter.mpr
        ⟨avail j seen (done.mono (Nat.le_of_lt lt) (fun _ => id)),decide_eq_true ne⟩
    intro b m
    have child : Within s P k (extend [] b) := tight b m
    simp only [extend,List.append_nil] at child
    exact visit_complete (fun x Q step => table_complete next step) child
  · exact ⟨[],rfl,by simp⟩
termination_by n
decreasing_by assumption

theorem run_exact (s g P) : Pass (run s g) P ↔ Ends s P g := by
  constructor
  · exact visit_sound (fun _ _ => table_sound)
  · rintro ⟨n,h⟩
    have avail : Available s s.heads n := fun _ mem _ => mem
    exact visit_complete (fun _ _ => table_complete avail) h

theorem done_exact (s g) : (run s g).isSome = true ↔ Done s g := by
  rw [Done,← run_exact]
  simp [Pass,Option.isSome_iff_exists]

end Fresh.Interval.Where.Stack
