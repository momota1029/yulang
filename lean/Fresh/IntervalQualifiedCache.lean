import Fresh.IntervalSettle

/-!
Freezing a role may add a lower bound on the result of its caller.
That caller has no published frame. Earlier components need neither
a new table nor a new proof of their dependencies.
-/
namespace Fresh.Interval.Scc

theorem Program.Built.rebound {p : Program} {a : Cache} (built : p.Built a)
    {bs : Nat → Center.System} (agree : ∀ i, Known a i → bs i = p.bounds i) :
    Program.Built {p with bounds := bs} a := by
  induction built with
  | nil => exact .nil
  | @push old root _ dec miss avail ih =>
    have prev := ih fun i h => agree i ((known_cons _ _ _).mpr (.inr h))
    have same : (p.members root).flatMap bs = (p.members root).flatMap p.bounds := by
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro i m
      exact agree i ((known_cons _ _ _).mpr (.inl m))
    have eq : Program.frame {p with bounds := bs} root old = p.frame root old := by
      simp only [frame,build]
      change Frame.mk (p.members root) (LetPoly.save p.variance
        ((LetPoly.Formula.free ((p.members root).flatMap bs)).both _)) = _
      rw [same]
      rfl
    rw [← eq]
    exact .push prev dec miss avail

namespace Constrained
variable {g : Group} {sc : Scopes} {s : Selection} {ds : List Dot} {st : State} {a : Cache}

private theorem known_members (built : (s.program g).Built a) {i} (hit : Known a i)
    {j} (mem : j ∈ (s.raw g).members i) : Known a j := by
  have path := ((Program.members_exact _ _ _).mp mem).2.1
  change Components.Path (s.program g).graph i j at path
  clear mem
  induction path with
  | refl => exact hit
  | next _ edge ih => exact built.edge ih edge

private theorem filter_empty {f : Guard → Bool} {rs : List Guard}
    (excluded : ∀ r ∈ rs, ¬ f r = true) : rs.filter f = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨no,tail⟩ := List.forall_mem_cons.mp excluded
    rw [List.filter_cons,ite_eq_right no,ih tail]

theorem Move.advance (h : Move g sc s ds st) (built : (s.program g).Built a)
    (clean : Clean a ds) : (st.1.program g).Built a ∧ Clean a st.2 := by
  cases h with
  | @nominal b round _ =>
    constructor
    · have fresh := round.fresh clean
      have enlarged := built.extend fresh
      rw [Selection.program,← Online.append_stage] at enlarged
      apply enlarged.rebound (bs := (s.take b.chosen).bounds g)
      intro i hit
      have unchanged : ((s.take b.chosen).raw g).members i = (s.raw g).members i := by
        unfold Selection.take Selection.raw
        dsimp only
        rw [Online.append_stage]
        exact built.members_fixed hit fresh
      change (s.take b.chosen).bounds g i = s.bounds g i
      rw [Selection.bounds,unchanged]
      rfl
    · exact round.clean clean
  | @freeze b rs _ _ fb =>
    refine ⟨?_,fun d m => clean d (List.mem_filter.mp m).1⟩
    have unseen (r) (m : r ∈ rs) : ¬ Known a r.dot.site.caller := by
      have e : r.dot ∈ settling (s.program g) ds g.registry sc := fb.1 ▸ List.mem_map_of_mem m
      exact clean _ (List.mem_filter.mp e).1
    have absent (i) (hit : Known a i) : rs.flatMap (·.bound i) = [] := by
      suffices ∀ c, c ∉ rs.flatMap (·.bound i) by
        cases e : rs.flatMap (·.bound i) with
        | nil => rfl
        | cons x xs => exact False.elim (this x (by rw [e]; exact List.mem_cons_self))
      intro c mem
      obtain ⟨r,m,incl⟩ := List.mem_flatMap.mp mem
      have ne : r.dot.site.caller ≠ i := fun eq => unseen _ m (eq.symm ▸ hit)
      cases act : r.action <;> simp [Guard.bound,act,ne] at incl
    apply built.rebound (bs := (s.keep rs).bounds g)
    intro i hit
    have outside : active rs ((s.raw g).members i) = [] := by
      apply filter_empty
      intro r m
      exact fun h => unseen _ m (known_members built hit (of_decide_eq_true h))
    have other : owned rs i = [] := by
      apply filter_empty
      intro r m
      intro eq
      exact unseen _ m ((of_decide_eq_true eq).symm ▸ hit)
    change (g.bounds i ++ (s.guards ++ rs).flatMap (·.bound i)) ++
        links (s.guards ++ rs) ((s.raw g).members i) i =
      (g.bounds i ++ s.guards.flatMap (·.bound i)) ++ links s.guards ((s.raw g).members i) i
    unfold active at outside
    unfold owned at other
    simp only [List.flatMap_append,absent _ hit,List.append_nil,links,active,owned,
      List.filter_append,outside,other]

end Constrained
end Fresh.Interval.Scc
