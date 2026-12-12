import Fresh.EffectMethodWave

/-! The rounds have no dependence on declaration order, on the
    enumeration of sites or on the order in which row facts arrive. -/
namespace Fresh.Effect.Dot.Feedback
open Block (Member snapshot)

variable {ds es : List Member} {ws vs : List Watch} {r : Result}

theorem Resolves.sites (h : Resolves ds ws r) :
    (r.plan.map Prod.fst ++ r.rest).Perm ws := by
  induction h with
  | stop => exact .refl _
  | @step ds ws f r _ _ _ ih =>
    simp only [Result.prepend,List.map_append,List.append_assoc]
    exact (ih.append_left _).trans (partition f ws)

theorem Resolves.bound (h : Resolves ds ws r) :
    r.rounds ≤ r.plan.length ∧ r.plan.length + r.rest.length = ws.length := by
  have count := h.sites.length_eq
  rw [List.length_append,List.length_map] at count
  refine ⟨?_,count⟩
  clear count
  induction h with
  | stop => exact Nat.le_refl _
  | step _ more _ ih =>
    have pos := List.length_pos_iff.mpr more
    simp only [Result.prepend,List.length_append]
    omega

theorem Resolves.terminal (h : Resolves ds ws r) {w} (m : w ∈ r.rest) (p d) :
    ¬ w.site.Answers (fun q => Block.Forced (rows ds r.plan) (w.producer,.known q))
      (.unique (.effect p d)) := by
  induction h with
  | @stop ds ws f ok done =>
    simp only [rows,List.map_nil,List.append_nil,← ok w p d]
    intro eq
    have hit : (w,p,d) ∈ picked f ws :=
      List.mem_filterMap.mpr ⟨w,m,by simp [eq]⟩
    rw [done] at hit
    contradiction
  | step _ _ _ ih =>
    simpa only [rows,Result.prepend,List.map_append,List.append_assoc] using ih m

theorem Resolves.reordered (h : Resolves ds ws r) (members : ds.Perm es)
    (sites : ws.Perm vs) :
    r.plan.Perm (run es vs).plan ∧ r.rest.Perm (run es vs).rest ∧
    r.rounds = (run es vs).rounds := by
  have same {xs ys : List Member} (e : xs.Perm ys) {f} (ok : Lookup xs f) :
      f = probe (snapshot ys) := by
    rw [ok.unique]
    funext w
    simp only [probe,answer,w.site.reordered (fun _ => e.mem_iff)]
  induction h generalizing es vs with
  | @stop ds ws f ok done =>
    rw [run,← same members ok]
    have eq : picked f vs = [] := by
      exact ((List.Perm.filterMap _ sites).symm.trans (List.Perm.of_eq done)).eq_nil
    simp only [eq,↓reduceDIte]
    exact ⟨.nil,sites,trivial⟩
  | @step ds ws f r ok more _ ih =>
    have picks : (picked f ws).Perm (picked f vs) := sites.filterMap _
    have nonempty : picked f vs ≠ [] := fun h => more ((h ▸ picks : (picked f ws).Perm []).eq_nil)
    obtain ⟨a,b,c⟩ := ih (members.append (picks.map edge)) (sites.filter _)
    rw [run,← same members ok]
    simp only [nonempty,↓reduceDIte,Result.prepend]
    exact ⟨picks.append a,b,congrArg Nat.succ c⟩

theorem reordered (members : ds.Perm es) (sites : ws.Perm vs) :
    let x := run ds ws
    let y := run es vs
    x.plan.Perm y.plan ∧ x.rest.Perm y.rest ∧ x.rounds = y.rounds ∧
    Block.validate (rows ds x.plan) = Block.validate (rows es y.plan) ∧
    (∀ f, f ∈ snapshot (rows ds x.plan) ↔ f ∈ snapshot (rows es y.plan)) ∧
    ∀ w, answer (snapshot (rows ds x.plan)) w = answer (snapshot (rows es y.plan)) w := by
  obtain ⟨a,b,c⟩ := (run_sound _ _).reordered members sites
  have e := members.append (a.map edge)
  refine ⟨a,b,c,Block.order_independent (fun _ => e.mem_iff),?_,?_⟩
  · intro f
    rw [Block.snapshot_exact,Block.snapshot_exact]
    exact Block.forced_congr (fun _ => e.mem_iff) f
  · exact fun w => w.site.reordered (fun _ => e.mem_iff) _

end Fresh.Effect.Dot.Feedback
