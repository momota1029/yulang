import Fresh.IntervalPairWork

namespace Fresh.Interval.Rigid.Pair

structure Inv (v : Labels) (cs : Constraints) (k : Nat) (seen todo : List Fact) : Prop where
  unique : seen.Nodup
  budget : seen.length + k = limit cs
  live : ∀ x ∈ seen ++ todo, Inside cs x
  seed : seeds cs ⊆ seen ++ todo
  one : ∀ {f}, f ∈ seen → unary v f ⊆ seen ++ todo
  two : ∀ {f h}, f ∈ seen → h ∈ seen → combine f h ⊆ seen ++ todo

variable {v : Labels} {cs : Constraints} {k : Nat} {a b : Fact} {seen todo : List Fact}

theorem Inv.skip (h : Inv v cs k seen (a::todo)) (dup : a ∈ seen) : Inv v cs k seen todo := by
  have sub : seen ++ a::todo ⊆ seen ++ todo := by
    intro t m
    rcases List.mem_append.mp m with p | p
    · exact List.mem_append_left _ p
    rcases List.mem_cons.mp p with rfl | m
    · exact List.mem_append_left _ dup
    · exact List.mem_append_right _ m
  refine ⟨h.unique,h.budget,?_,List.Subset.trans h.seed sub,
    fun p => List.Subset.trans (h.one p) sub,fun p q => List.Subset.trans (h.two p q) sub⟩
  intro t m
  exact h.live _ ((List.mem_append.mp m).elim (List.mem_append_left _)
    (fun p => List.mem_append_right _ (.tail _ p)))

theorem Inv.advance (h : Inv v cs (k+1) seen (a::todo)) (new : a ∉ seen) :
    Inv v cs k (a::seen) (fire v seen a ++ todo) := by
  let ys := (a::seen) ++ (fire v seen a ++ todo)
  have sub : seen ++ a::todo ⊆ ys := by
    intro t m
    simp only [ys,List.mem_append,List.mem_cons] at m ⊢
    exact m.elim (fun p => .inl (.inr p)) (fun p => p.elim (fun e => .inl (.inl e))
      (fun q => .inr (.inr q)))
  have fired : fire v seen a ⊆ ys :=
    fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have old : ∀ x ∈ seen, Inside cs x := fun _ m => h.live _ (List.mem_append_left _ m)
  have head := h.live a (List.mem_append_right _ (.head _))
  have pair {x} (p : x ∈ a::seen) :
      combine a x ⊆ ys ∧ combine x a ⊆ ys :=
    List.append_subset.mp (fun _ m => fired (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨x,p,m⟩)))
  refine ⟨List.nodup_cons.mpr ⟨new,h.unique⟩,?_,?_,List.Subset.trans h.seed sub,?_,?_⟩
  · have := h.budget
    rw [List.length_cons]; omega
  · intro x m
    rcases List.mem_append.mp m with p|p
    · exact (List.mem_cons.mp p).elim (fun eq => eq ▸ head) (old x)
    · exact (List.mem_append.mp p).elim ((inside v cs).fire head old x)
        (fun t => h.live _ (List.mem_append_right _ (.tail _ t)))
  · intro x m
    rcases List.mem_cons.mp m with rfl|p
    · exact fun _ t => fired (List.mem_append_left _ t)
    · exact List.Subset.trans (h.one p) sub
  · intro x y p q
    rcases List.mem_cons.mp p with rfl|px
    · exact (pair q).1
    rcases List.mem_cons.mp q with rfl|q
    · exact (pair (.tail _ px)).2
    · exact List.Subset.trans (h.two px q) sub

theorem Inv.finish {k seen todo} (h : Inv v cs k seen todo) :
    let fs := (run v k seen todo).facts
    fs.Nodup ∧ Closed v cs (· ∈ fs) := by
  cases todo with
  | nil =>
    rw [run.eq_def]
    have keep : seen ++ [] ⊆ seen := by simp
    exact ⟨h.unique,fun _ m => keep (h.seed m),fun p _ m => keep (h.one p m),
      fun p q _ m => keep (h.two p q m)⟩
  | cons x xs =>
    rw [run.eq_def]
    dsimp only
    split
    next dup => exact (h.skip dup).finish
    next new =>
      cases k with
      | zero =>
        have bound := cap (List.nodup_cons.mpr ⟨new,h.unique⟩) (cs := cs)
          (fun t m => h.live _ (by
            rcases List.mem_cons.mp m with rfl|p
            · exact List.mem_append_right _ (.head _)
            · exact List.mem_append_left _ p))
        have := h.budget
        rw [List.length_cons] at bound
        exact False.elim (by omega)
      | succ k => exact (h.advance new).finish
termination_by (k,todo.length)

theorem complete (v cs) : (compute v cs).facts.Nodup ∧ Closed v cs (· ∈ (compute v cs).facts) :=
  Inv.finish ⟨.nil,by simp,(inside v cs).seed,List.Subset.refl _,by simp,by simp⟩

end Fresh.Interval.Rigid.Pair
