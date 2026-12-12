import Fresh.IntervalMemoSolver

/-! The expansion trace counts an interrupted composite as well as a
    completed one. Leaves and memo hits each cost one visit. -/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

structure Recorded (g : Graph) (seen : List Span) (st : Store) : Prop where
  unique : (st.table.map Prod.fst).Nodup
  inside : st.table.map Prod.fst ⊆ g.space
  away : ∀ a ∈ st.table.map Prod.fst, a ∉ seen
  equations : st.pending.length ≤ 2 * g.ns.length * st.table.length

variable {v : Labels} {g : Graph} {seen : List Span} {st : Store} {s : Span}

theorem Recorded.push (h : Recorded g seen st) (miss : st.table.lookup s = none) :
    Recorded g (s::seen) st := by
  refine ⟨h.unique,h.inside,?_,h.equations⟩
  intro t m hit
  rcases List.mem_cons.mp hit with rfl | old
  · obtain ⟨p,m,e⟩ := List.mem_map.mp m
    exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp miss _ m)) e.symm
  · exact h.away _ m old

theorem Recorded.pop (h : Recorded g (s::seen) st) (mem : s ∈ g.space) (fresh : s ∉ seen) {es : Constraints}
    (size : es.length ≤ 2 * g.ns.length) (val) :
    Recorded g seen (save st s es val).store := by
  refine ⟨List.nodup_cons.mpr ⟨fun m => h.away s m (.head _),h.unique⟩,
    List.cons_subset.mpr ⟨mem,h.inside⟩,?_,?_⟩
  · intro t m e
    rcases List.mem_cons.mp m with rfl | old
    · exact fresh e
    · exact h.away _ old (.tail _ e)
  · simp only [save,List.length_cons,List.length_append,Nat.mul_succ]
    have eqs := h.equations
    omega

private theorem field_edges {k es a} (mem : s ∈ g.space)
    (eq : view v g s = .field k es a) : es.length ≤ 2 * g.ns.length := by
  have len := Graph.hi_length mem
  cases h : s.hi with
  | nil => simp [view,h] at eq
  | cons t ts =>
    cases t <;> simp [view,h] at eq
    split at eq
    · simp at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      rw [h,List.length_cons] at len
      simp only [equate,List.length_flatMap,List.length_cons,List.length_nil,List.map_const',
        List.sum_replicate_nat]
      omega
    · simp at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact Nat.zero_le _

def Visits (st out : Store) (roots : Nat) :=
  out.visits + 2 * st.table.length ≤ st.visits + roots + 2 * out.table.length

theorem visit_cost (v : Labels) (g : Graph) (seen : List Span) (st : Store)
    (a : Key g) (ok : Recorded g seen st) :
    let t := (visit v g seen st a).store
    Recorded g seen t ∧ Visits st t 1 := by
  rw [visit]
  split
  · exact ⟨⟨ok.unique,ok.inside,ok.away,ok.equations⟩,Nat.le_refl _⟩
  next fresh =>
    cases miss : st.table.lookup a.val with
    | some => exact ⟨⟨ok.unique,ok.inside,ok.away,ok.equations⟩,Nat.le_refl _⟩
    | none =>
      have active := ok.push miss
      cases eq : view v g a.val with
      | leaf => exact ⟨⟨ok.unique,ok.inside,ok.away,ok.equations⟩,Nat.le_refl _⟩
      | field k es child =>
        obtain ⟨covered,cost⟩ := visit_cost v g _ _ child active
        refine ⟨covered.pop a.property fresh (field_edges a.property eq) _,?_⟩
        simp only [Visits,save,List.length_cons] at cost ⊢
        omega
      | arr arg out =>
        obtain ⟨left,first⟩ := visit_cost v g _ _ arg active
        dsimp only
        split
        · refine ⟨left.pop a.property fresh (Nat.zero_le _) _,?_⟩
          simp only [Visits,save,List.length_cons] at first ⊢
          omega
        · obtain ⟨right,last⟩ := visit_cost v g _ _ out left
          refine ⟨right.pop a.property fresh (Nat.zero_le _) _,?_⟩
          simp only [Visits,save,List.length_cons] at first last ⊢
          omega
termination_by (g.remaining seen).length
decreasing_by all_goals exact Graph.decrease a.property (by assumption)

end Fresh.Interval.Rigid.Memo
