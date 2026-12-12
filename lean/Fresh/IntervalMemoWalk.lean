import Fresh.IntervalUnroll

/-!
Evaluate a round by depth-first search. A hit on the active path
rejects the round. A hit on a completed span shares the value and
does not re-emit its invariant equations. The table is also the trace
of expansions. An interrupted expansion has no value, and the caller
propagates that failure without making any more visits.
-/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

structure Store where
  table : List (Span × Option Input) := []
  pending : Constraints := []
  visits : Nat := 0

structure Reply where
  store : Store
  value : Option Input

def stop (st : Store) (value : Option Input) : Reply :=
  ⟨{st with visits := st.visits + 1},value⟩

def save (st : Store) (s : Span) (es : Constraints) (value : Option Input) : Reply :=
  ⟨⟨(s,value)::st.table,es ++ st.pending,st.visits + 1⟩,value⟩

def visit (v : Labels) (g : Graph) (seen : List Span) (st : Store) (a : Key g) : Reply :=
  if a.val ∈ seen then stop st none else
  match st.table.lookup a.val with
  | some value => stop st value
  | none =>
    match view v g a.val with
    | .leaf t => stop st (some t)
    | .field k es child =>
      let r := visit v g (a.val::seen) st child
      save r.store a.val es (r.value.map (.field k))
    | .arr arg out =>
      let l := visit v g (a.val::seen) st arg
      match l.value with
      | none => save l.store a.val [] none
      | some x =>
        let r := visit v g (a.val::seen) l.store out
        save r.store a.val [] (r.value.map (.arr x))
termination_by (g.remaining seen).length
decreasing_by all_goals exact Graph.decrease a.property (by assumption)

def Store.Sound (v : Labels) (g : Graph) (st : Store) :=
  ∀ s value, st.table.lookup s = some value → ∀ d, Full v g s d →
    value = some d.val ∧ d.extra ⊆ st.pending

structure Success (v : Labels) (g : Graph) (st : Store) (d : Draft) (r : Reply) : Prop where
  done : r.value = some d.val
  sound : r.store.Sound v g
  keep : st.pending ⊆ r.store.pending
  produced : d.extra ⊆ r.store.pending
  only : r.store.pending ⊆ d.extra ++ st.pending

variable {v : Labels} {g : Graph} {st : Store} {s : Span} {d : Draft}

theorem Store.Sound.remember (ok : st.Sound v g) (h : Full v g s d)
    (es : Constraints) (sub : d.extra ⊆ es ++ st.pending) :
    (save st s es (some d.val)).store.Sound v g := by
  intro t value hit r full
  by_cases eq : t = s
  · subst t
    simp [save] at hit
    rw [← hit,← h.unique full]
    exact ⟨rfl,sub⟩
  · simp only [save,List.lookup_cons,show (t == s) = false from beq_eq_false_iff_ne.mpr eq] at hit
    obtain ⟨e,keep⟩ := ok _ _ hit _ full
    exact ⟨e,fun _ m => List.mem_append_right _ (keep m)⟩

theorem Store.Sound.hit (ok : st.Sound v g) (h : Full v g s d)
    {t} (hit : st.table.lookup s = some t) : Success v g st d (stop st t) :=
  let data := ok _ _ hit _ h
  ⟨data.1,ok,List.Subset.refl _,data.2,List.subset_append_right _ _⟩

theorem success (a : Key g) (h : Full v g a.val d) (seen : List Span)
    (safe : Avoid v g seen d) (ok : st.Sound v g) :
    Success v g st d (visit v g seen st a) := by
  obtain ⟨s,m⟩ := a
  dsimp only at h
  induction h generalizing seen st with
  | leaf eq =>
    rw [visit,ite_eq_right ((Full.leaf eq).fresh safe)]
    cases hit : st.table.lookup _ with
    | some t => exact ok.hit (.leaf eq) hit
    | none =>
      simp only [eq]
      exact ⟨rfl,ok,List.Subset.refl _,List.nil_subset _,List.Subset.refl _⟩
  | @field s k es r a eq sub ih =>
    have parent := Full.field eq sub
    rw [visit,ite_eq_right (parent.fresh safe)]
    cases hit : st.table.lookup _ with
    | some t => exact ok.hit parent hit
    | none =>
      simp only [eq]
      have next := ih _ (parent.descend safe (by simp [wrap]; omega)) ok a.property
      rw [next.done,Option.map_some]
      have inc : (wrap k es r).extra ⊆ es ++ (visit v g (s::seen) st a).store.pending :=
        List.append_subset.mpr ⟨List.subset_append_left _ _,
          List.Subset.trans next.produced (List.subset_append_right _ _)⟩
      refine ⟨rfl,next.sound.remember parent es inc,
        List.Subset.trans next.keep (List.subset_append_right _ _),inc,?_⟩
      simp only [save,wrap,List.append_assoc]
      exact List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans next.only (List.subset_append_right _ _)⟩
  | @arr s r u a b eq l r ia ib =>
    have parent := Full.arr eq l r
    rw [visit,ite_eq_right (parent.fresh safe)]
    cases hit : st.table.lookup _ with
    | some t => exact ok.hit parent hit
    | none =>
      simp only [eq]
      have left := ia _ (parent.descend safe (by simp [arrowDraft]; omega)) ok a.property
      have right := ib _ (parent.descend safe (by simp [arrowDraft]; omega)) left.sound b.property
      simp only [left.done,right.done,Option.map_some]
      have inc := List.append_subset.mpr
        ⟨List.Subset.trans left.produced right.keep,right.produced⟩
      refine ⟨rfl,right.sound.remember parent [] inc,
        List.Subset.trans left.keep right.keep,inc,?_⟩
      apply List.Subset.trans right.only
      simp only [arrowDraft,List.append_assoc]
      refine List.append_subset.mpr ⟨List.Subset.trans (List.subset_append_left _ _)
        (List.subset_append_right _ _),List.Subset.trans left.only ?_⟩
      exact List.append_subset.mpr ⟨List.subset_append_left _ _,
        List.Subset.trans (List.subset_append_right _ _) (List.subset_append_right _ _)⟩

end Fresh.Interval.Rigid.Memo
