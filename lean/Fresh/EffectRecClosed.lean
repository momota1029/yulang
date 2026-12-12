import Fresh.EffectRecCompile

namespace Fresh.Effect.Branch.Regular
variable {N A : Type} [DecidableEq N] [DecidableEq A] {rs : System N A}

theorem solved_step {r} (m : r ∈ rs) :
    Step (fun i h => (i,h) ∈ solve rs) r := by
  have fire : ∀ c ∈ clauses (heads rs) r,
      (∀ a ∈ c.needs, a ∈ solve rs) → c.head ∈ solve rs :=
    fun c b => Horn.closed _ _ c (List.mem_flatMap.mpr ⟨_,m,b⟩)
  cases r with
  | emit i e =>
    cases e with
    | atom | bit => exact fire _ (.head _) (by simp)
    | edge t j =>
      intro h b
      exact fire _ (List.mem_map.mpr ⟨h,origin b,rfl⟩) (by simpa using b)
  | flow =>
    intro h b a
    exact fire _ (List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨origin b,a⟩,rfl⟩)
      (by simpa using b)
  | pop i t j =>
    intro k h a b
    refine fire ⟨(i,h),[(j,.edge t k),(k,h)]⟩ ?_ (by simp [a,b])
    refine List.mem_flatMap.mpr ⟨_,origin a,?_⟩
    simp only [ite_true]
    exact List.mem_map.mpr ⟨_,origin b,rfl⟩
  | visible i j k =>
    intro h l a b e
    refine fire ⟨(i,h),[(j,h),(k,l)]⟩ ?_ (by simp [a,b])
    exact List.mem_flatMap.mpr ⟨_,origin a,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨origin b,decide_eq_true e⟩,rfl⟩⟩

theorem solved (rs : System N A) : Model rs (Path (solve rs)) := by
  intro r m
  have f := solved_step m
  cases r with
  | emit i e =>
    intro x h
    cases h with
    | atom => exact .atom f
    | bit => exact .bit f
    | edge t p =>
      obtain ⟨_,b,_⟩ := path_iff.mp p
      exact .edge (f _ b) p
  | flow =>
    intro x m ok
    obtain ⟨h,b,d⟩ := path_iff.mp m
    rw [d.name,d.bool] at ok
    exact path_iff.mpr ⟨_,f _ b ok,d⟩
  | pop =>
    intro x m
    cases m with
    | edge e child =>
      obtain ⟨_,b,d⟩ := path_iff.mp child
      exact path_iff.mpr ⟨_,f _ _ e b,d⟩
  | visible =>
    intro x y a b e
    obtain ⟨_,u,d⟩ := path_iff.mp a
    obtain ⟨_,v,g⟩ := path_iff.mp b
    rw [d.name,g.name] at e
    exact path_iff.mpr ⟨_,f _ _ u v e,d⟩

end Fresh.Effect.Branch.Regular
