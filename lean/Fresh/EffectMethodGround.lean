import Fresh.EffectMethodOrder

/-! The evidence for an effect reference precedes its entire wave.
    A committed parent remains visible even if uniqueness is later lost. -/
namespace Fresh.Effect.Dot.Feedback
open Block (Member Forced)

variable {ds : List Member} {ws : List Watch} {r : Result}
  {w : Watch} {p d : Nat}

theorem Resolves.history (h : Resolves ds ws r) (m : (w,p,d) ∈ r.plan) :
    ∃ before after, r.plan = before ++ after ∧ (w,p,d) ∈ after ∧
      w.site.Answers (fun q => Forced (rows ds before) (w.producer,.known q))
        (.unique (.effect p d)) := by
  induction h with
  | stop => contradiction
  | @step ds ws f r ok _ _ ih =>
    rcases List.mem_append.mp m with new | old
    · obtain ⟨v,_,eq⟩ := List.mem_filterMap.mp new
      obtain ⟨pair,hit,e⟩ := Option.map_eq_some_iff.mp eq
      cases e
      exact ⟨[],_,rfl,m,by simpa only [rows,List.map_nil,List.append_nil] using (ok w p d).mp hit⟩
    · obtain ⟨prior,tail,eq,mem,chosen⟩ := ih old
      exact ⟨picked f ws ++ prior,tail,by simp [Result.prepend,eq],mem,
        by simpa only [rows,List.map_append,List.append_assoc] using chosen⟩

theorem Resolves.visible (h : Resolves ds ws r) (m : (w,p,d) ∈ r.plan) :
    Forced (rows ds r.plan) (w.producer,.known p) ∧ w.site.methods p w.site.name = some d := by
  obtain ⟨prior,tail,eq,_,chosen⟩ := h.history m
  obtain ⟨_,_,thenVisible,decl⟩ := chosen.1
  refine ⟨?_,decl⟩
  rw [eq,rows,List.map_append,← List.append_assoc]
  intro model valid
  exact thenVisible model fun i mi => valid i (List.mem_append_left _ mi)

theorem no_bootstrap (ds ws)
    (no : ∀ w ∈ ws, ∀ p d, ¬ w.site.Answers
      (fun q => Forced ds (w.producer,.known q)) (.unique (.effect p d))) :
    run ds ws = ⟨[],ws,0⟩ := by
  apply (run_exact ..).mpr
  apply Resolves.stop (probe_exact ds)
  apply List.filterMap_eq_nil_iff.mpr
  intro w m
  cases eq : probe (Block.snapshot ds) w with
  | none => rfl
  | some hit =>
    exact False.elim (no _ m hit.1 hit.2 ((probe_exact ds w _ _).mp eq))

end Fresh.Effect.Dot.Feedback
