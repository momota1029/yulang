import Fresh.IntervalProjection

/-! One side of a projection reads at most the selected reflexive
    entries plus each non-reflexive edge once. Only distinct rigid
    endpoints have to be put into canonical order. -/
namespace Fresh.Interval.Indexed.Projection
open Refine

variable {cs : Constraints} (c : Closed cs)

theorem single_row (up : Bool) (x : I) :
    (x :: (if up then c.g.upper x else c.g.lower x)).Nodup := by
  cases up
  · exact List.nodup_cons.mpr
      ⟨fun m => c.inv.strict _ ((c.inv.rows.lo _ _).mp m) rfl,c.inv.rows.uniqueLower x⟩
  · exact List.nodup_cons.mpr
      ⟨fun m => c.inv.strict _ ((c.inv.rows.hi _ _).mp m) rfl,c.inv.rows.unique x⟩

private def owner (up : Bool) (e : Edge) := if up then e.1 else e.2

private theorem degree (up : Bool) (x : I) :
    (if up then c.g.upper x else c.g.lower x).length ≤
      (c.g.done.filter fun e => decide (owner up e = x)).length := by
  cases up
  · exact Nat.le_of_eq (c.inv.rows.incoming x)
  · let ys := c.g.done.filter fun e => decide (e.1 = x)
    have sub : c.g.upper x ⊆ ys.map Prod.snd := by
      intro y m
      exact List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨(c.inv.rows.hi _ _).mp m,
        decide_eq_true rfl⟩,rfl⟩
    have h := count_subset (c.inv.rows.unique x) sub
    rw [List.length_map] at h
    exact h

private theorem read_once (up : Bool) (xs : List I) (nd : xs.Nodup) :
    (xs.flatMap fun x => x :: (if up then c.g.upper x else c.g.lower x)).length ≤
      xs.length + (c.g.done.filter fun e => decide (owner up e ∈ xs)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    let row := fun e => decide (owner up e = x)
    let use := fun e => decide (owner up e ∈ x :: xs)
    have h := (List.filter_append_perm row (c.g.done.filter use)).length_eq
    rw [List.length_append,List.filter_filter,List.filter_filter] at h
    have here : (fun e => row e && use e) = row := by
      funext e
      by_cases eq : owner up e = x <;> simp [row,use,eq]
    have later : (fun e => (!row e) && use e) = fun e => decide (owner up e ∈ xs) := by
      funext e
      by_cases eq : owner up e = x <;> simp [row,use,eq,fresh]
    rw [here,later] at h
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have rest := ih tail
    have head := degree c up x
    unfold row use at h
    omega

theorem entries_bound (up xs) :
    (entries c up xs).length ≤ (keys cs xs).length + c.g.done.length :=
  Nat.le_trans (read_once c up _ (erase_nodup _))
    (Nat.add_le_add_left (List.length_filter_le _ _) _)

theorem keys_bound (cs xs) :
    (keys cs xs).length ≤ xs.length ∧ (keys cs xs).length ≤ (nodes cs).length := by
  have nd : (keys cs xs).Nodup := erase_nodup _
  exact ⟨count_subset nd (fun _ h => ((keys_mem _ _ _).mp h).1),
    count_subset nd (fun _ h => ((keys_mem _ _ _).mp h).2)⟩

theorem rigid_bound (up xs) :
    (rigid c up xs).Nodup ∧ (rigid c up xs).length ≤ (nodes cs).length := by
  refine ⟨erase_nodup _,count_subset (erase_nodup _) ?_⟩
  intro a m
  have e := (List.mem_filter.mp (List.mem_eraseDups.mp m)).1
  cases up
  · obtain ⟨_,_,h⟩ := (lower _ _ _).mp e
    exact ((saturate_iff _ _ _).mp h).valid.1
  · obtain ⟨_,_,h⟩ := (upper _ _ _).mp e
    exact ((saturate_iff _ _ _).mp h).valid.2

end Fresh.Interval.Indexed.Projection
