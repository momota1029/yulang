import Fresh.IntervalRows

/-!
A processed edge and a queued edge both count as known. The index
only contains processed edges. Transitivity is recorded when the
second premise is popped, including across separate input batches.
-/
namespace Fresh.Interval.Indexed
open Refine

structure Inv (cs : Constraints) (g : Graph) (s : Stack) : Prop where
  rows : Rows g
  packed : Packed g.done s
  strict : ∀ e ∈ g.done, e.1 ≠ e.2
  valid : ∀ x y, s.mark (x,y) = true → Derived cs x y
  source : ∀ e ∈ cs, s.Has e
  down : ∀ {x y}, (x,y) ∈ g.done → ∀ e ∈ children x y, s.Has e
  trans : ∀ {x y z}, (x,y) ∈ g.done → (y,z) ∈ g.done → s.Has (x,z)
  work : s.trials = cs.length + volume g.upper g.done

variable {cs : Constraints} {g : Graph} {s : Stack} {x y : I} {rest : Constraints}

theorem Inv.done (v : Inv cs g s) (hit : (x,y) ∈ g.done) : Derived cs x y :=
  v.valid _ _ ((v.packed.exactMark _).mpr (.inr hit))

theorem Packed.strictMark {es : Constraints} (p : Packed es s)
    (strict : ∀ e ∈ es, e.1 ≠ e.2) (h : s.mark (x,y) = true) : x ≠ y :=
  ((p.exactMark _).mp h).elim (fun later => (p.fresh _ later).2) (strict _)

theorem Inv.strictAdd (v : Inv cs g s) (ne : x ≠ y) :
    ∀ e ∈ (g.add x y).done, e.1 ≠ e.2 := by
  intro e h
  rcases List.mem_cons.mp h with rfl | old
  · exact ne
  · exact v.strict _ old

def next (g : Graph) (s : Stack) (x y : I) (rest : Constraints) :=
  ({s with todo := rest} : Stack).feed (g.fire x y)

theorem Inv.step (v : Inv cs g s) (top : s.todo = (x,y)::rest) :
    Inv cs (g.add x y) (next g s x y rest) := by
  have head : (x,y) ∈ s.todo := by rw [top]; exact .head _
  obtain ⟨miss,ne⟩ := v.packed.fresh _ head
  have edge := v.valid x y ((v.packed.exactMark _).mpr (.inl head))
  have pack : Packed (g.add x y).done (next g s x y rest) :=
    (v.packed.pop top).feed _
  have iff (e) : (next g s x y rest).Has e ↔ s.Has e ∨ e ∈ g.fire x y :=
    Stack.has_feed _ _ _
  have keep {e} (h : s.Has e) := (iff e).mpr (.inl h)
  have emit {e} (h : e ∈ g.fire x y) := (iff e).mpr (.inr h)
  refine ⟨v.rows.add miss,pack,v.strictAdd ne,?_,fun e m => keep (v.source e m),?_,?_,?_⟩
  · intro a b h
    have diff := pack.strictMark (v.strictAdd ne) h
    rcases (iff _).mp (.inr h) with prev | new
    · exact v.valid _ _ (prev.resolve_left diff)
    rcases (v.rows.fire _ _ _ _).mp new with child | ⟨old,rfl⟩ | ⟨rfl,old⟩
    · exact edge.down child
    · exact (v.done old).trans edge
    · exact edge.trans (v.done old)
  · rintro a b h ⟨c,d⟩ e
    rcases List.mem_cons.mp h with eq | old
    · cases eq; exact emit ((v.rows.fire _ _ _ _).mpr (.inl e))
    · exact keep (v.down old _ e)
  · intro a b c l r
    rcases List.mem_cons.mp l with eq | left <;> rcases List.mem_cons.mp r with eq' | right
    · cases eq; exact False.elim (ne (congrArg Prod.fst eq').symm)
    · cases eq; exact emit ((v.rows.fire _ _ _ _).mpr (.inr (.inr ⟨rfl,right⟩)))
    · cases eq'; exact emit ((v.rows.fire _ _ _ _).mpr (.inr (.inl ⟨left,rfl⟩)))
    · exact keep (v.trans left right)
  · rw [next,Stack.trials_feed,v.rows.cost ne]
    exact congrArg (· + (g.fire x y).length) v.work |>.trans (Nat.add_assoc _ _ _)

theorem Inv.extend (v : Inv cs g s) (extra : Constraints) :
    Inv (cs ++ extra) g (s.feed extra) := by
  have keep {e} (h : s.Has e) := (s.has_feed extra e).mpr (.inl h)
  refine ⟨v.rows,v.packed.feed extra,v.strict,?_,?_,fun m e h => keep (v.down m e h),
    fun l r => keep (v.trans l r),?_⟩
  · intro a b h
    have diff := (v.packed.feed extra).strictMark v.strict h
    rcases (s.has_feed extra _).mp (.inr h) with old | added
    · have sub : cs ⊆ cs ++ extra := fun _ m => List.mem_append_left _ m
      exact (saturate_iff _ _ _).mp (Policy.least_sat (Policy.close_sat _)
        (List.Subset.trans sub (kept _))
        ((saturate_iff _ _ _).mpr (v.valid _ _ (old.resolve_left diff))))
    · exact .given (List.mem_append_right _ added)
  · intro e m
    exact (s.has_feed extra e).mpr ((List.mem_append.mp m).imp_left (v.source e))
  · rw [Stack.trials_feed,v.work,List.length_append]
    omega

theorem Inv.complete (v : Inv cs g s) (endStack : s.todo = []) (d : Derived cs x y) :
    x = y ∨ (x,y) ∈ g.done := by
  have hit {a b} (h : s.Has (a,b)) : a = b ∨ (a,b) ∈ g.done := by
    rcases h with eq | seen
    · exact .inl eq
    · exact .inr (((v.packed.exactMark _).mp seen).resolve_left (by simp [endStack]))
  induction d with
  | given m => exact hit (v.source _ m)
  | refl => exact .inl rfl
  | trans _ _ l r =>
    rcases l with rfl | left
    · exact r
    rcases r with rfl | right
    · exact .inr left
    · exact hit (v.trans left right)
  | @down a b c d _ m ih =>
    rcases ih with rfl | old
    · left
      cases a <;> simp [children] at m
      · exact m.1.trans m.2.symm
      · rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
    · exact hit (v.down old _ m)

end Fresh.Interval.Indexed
