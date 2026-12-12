import Fresh.IntervalUnifyStep

/-! The occurs check excludes a proper subtree of the same size.
    Eliminating the chosen name strictly shrinks a finite support. -/
namespace Fresh.Interval.Unify
open Named (Tree Value)
open Universal (subst names)

variable {α : Type} {x : α} {t : Tree α} {xs : List α}

theorem occurrence (h : x ∈ names t) (σ : α → Value) :
    t = .var x ∨ Where.nodes (σ x) < Where.nodes (subst σ t) := by
  induction t with
  | var i =>
    have e : x = i := List.mem_singleton.mp h
    exact .inl (by rw [e])
  | app f t ih =>
    right
    rw [subst,Where.nodes]
    rcases ih h with rfl | lt
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt lt
  | arr a b ha hb =>
    right
    rw [subst,Where.nodes]
    rcases List.mem_append.mp h with l | r
    · rcases ha l with rfl | lt
      · rw [subst]; omega
      · omega
    · rcases hb r with rfl | lt
      · rw [subst]; omega
      · omega
  | _ => contradiction

variable [DecidableEq α]

def replace (x : α) (t : Tree α) : α → Tree α := fun i => if i = x then t else .var i

def remove (x : α) (xs : List α) := xs.filter fun i => decide (i ≠ x)

def reduce (x : α) (t : Tree α) (es : Equations α) :=
  es.map fun e => (subst (replace x t) e.1,subst (replace x t) e.2)

theorem shorter (h : x ∈ xs) : (remove x xs).length < xs.length := by
  unfold remove
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a = x
    · subst a
      rw [List.filter_cons,ite_eq_right (by simp)]
      exact Nat.lt_succ_of_le List.filter_sublist.length_le
    · rw [List.filter_cons,ite_eq_left (decide_eq_true eq)]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp h).resolve_left (Ne.symm eq)))

theorem replace_fixed {σ : α → Value} (eq : σ x = subst σ t) :
    subst σ ∘ replace x t = σ := by
  funext i
  simp only [Function.comp_apply,replace]
  split
  · subst i; exact eq.symm
  · rfl

theorem replace_scope (ht : Covered xs t) (fresh : x ∉ names t)
    {u} (h : Covered xs u) : Covered (remove x xs) (subst (replace x t) u) := by
  induction u with
  | var j =>
    rw [subst,replace]
    split
    · intro i m
      exact List.mem_filter.mpr ⟨ht i m,decide_eq_true (by rintro rfl; exact fresh m)⟩
    · rename_i ne
      intro i m
      have e : i = j := List.mem_singleton.mp m
      subst i
      exact List.mem_filter.mpr ⟨h _ m,decide_eq_true ne⟩
  | app f u ih => exact ih h
  | arr a b ha hb =>
    rw [Covered,names,List.forall_mem_append] at h
    rw [subst,Covered,names,List.forall_mem_append]
    exact ⟨ha h.1,hb h.2⟩
  | _ => exact fun _ m => by contradiction

theorem reduce_scope (ht : Covered xs t) (fresh : x ∉ names t)
    {es} (h : Scoped xs es) : Scoped (remove x xs) (reduce x t es) := by
  rw [Scoped,reduce,List.forall_mem_map]
  exact fun e m => ⟨replace_scope ht fresh (h e m).1,replace_scope ht fresh (h e m).2⟩

theorem reduce_exact (x : α) (t es σ) :
    Solution (reduce x t es) σ ↔ Solution es (subst σ ∘ replace x t) := by
  simp only [Solution,reduce,List.forall_mem_map,Universal.compose]

end Fresh.Interval.Unify
