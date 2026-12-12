import Fresh.IntervalMemoLeast

/-! The final closed edge set determines the candidate, including when
    the ordering of upper bounds changes at invariant constructors. -/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

variable {g h : Graph} {cs : Constraints} {s t : Span} {v : Labels} {x : Input}

private theorem forces (st : Incl s t) (ts : Incl t s) {k} (f : Forces s k) :
    Forces t k := by
  obtain ⟨u,m⟩ := List.exists_mem_of_ne_nil _ f.1
  exact ⟨List.ne_nil_of_mem (st.2 m),fun _ e => f.2 _ (ts.2 e)⟩

theorem transport (gh : Extends g h) (hg : Extends h g)
    (st : Incl s t) (ts : Incl t s) (built : Built v g s x) : Built v h t x := by
  induction x generalizing s t with
  | any =>
    change t.hi = []
    cases eq : t.hi with
    | nil => rfl
    | cons a as =>
      have m := ts.2 (show a ∈ t.hi by simp [eq])
      exact False.elim (List.not_mem_nil (built ▸ m))
  | atom => exact forces st ts built
  | field k a ih =>
    refine ⟨forces st ts built.1,?_⟩
    have down := built.2
    cases inv : v k <;> simp only [inv,Bool.false_eq_true,↓reduceIte] at down ⊢
    · exact ih (gh.step st false) (hg.step ts false) down
    · exact fun u m => ih (gh.span _) (hg.span _) (down u (ts.2 m))
  | arr a b ia ib =>
    exact ⟨forces st ts built.1,ia (gh.step st true) (hg.step ts true) built.2.1,
      ib (gh.step st false) (hg.step ts false) built.2.2⟩

private theorem outside (v : Labels) (g : Graph) {i} (out : I.hole i ∉ g.ns) :
    (Rigid.scan v g).candidate i = .any := by
  unfold Rigid.scan
  generalize g.ns = ns at out ⊢
  induction ns with
  | nil => rfl
  | cons a as ih =>
    simp only [List.mem_cons,not_or] at out
    simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr out.1]
    exact ih out.2

theorem same_candidate {ds} (l : Final v cs) (r : Final v ds)
    (lr : Extends (graph cs) (graph ds)) (rl : Extends (graph ds) (graph cs)) :
    (Rigid.scan v (graph cs)).candidate = (Rigid.scan v (graph ds)).candidate := by
  funext i
  by_cases m : I.hole i ∈ nodes cs
  · have n := lr.nodes m
    obtain ⟨_,a⟩ := l.solved
    obtain ⟨_,b⟩ := r.solved
    rw [lookup m,lookup n]
    exact Built.unique (transport lr rl (lr.span _) (rl.span _)
      (stable_entry (closure a) (saturated cs) l.stable m))
      (stable_entry (closure b) (saturated ds) r.stable n)
  · exact (outside v (graph cs) m).trans
      (outside v (graph ds) (fun n => m (rl.nodes n))).symm

theorem reference_candidate (v ns cs) :
    (Rigid.run v ns cs).witness = (Rigid.scan v (graph (Rigid.run v ns cs).problem)).candidate := by
  rw [Rigid.run]
  split
  · rfl
  · exact reference_candidate _ _ _
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem memo_candidate {ns cs r} (ok : (run v ns cs).result = some r) :
    r.witness = (scan v (graph r.problem)).candidate := by
  rw [run] at ok
  dsimp only at ok
  split at ok
  · contradiction
  split at ok
  · cases ok; rfl
  · exact memo_candidate ok
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem witness_eq {r} (ok : checked v cs = some r) :
    r.witness = (result v cs).witness := by
  obtain ⟨lr,rl⟩ := agreement ok
  have good := sound_checked ok
  have sat := good.witness
  have rsat := (good.same _).mpr sat
  have eq := same_candidate
    ⟨⟨_,rsat⟩,good.fixedPoint⟩ ⟨⟨_,(result_exact _ _ _).mpr sat⟩,(result_ok sat).1⟩ lr rl
  unfold checked at ok
  obtain ⟨_,runEq,test⟩ := Option.bind_eq_some_iff.mp ok
  split at test
  · cases test
    exact (memo_candidate runEq).trans ((candidate (g := graph _) (closure rsat)).trans
      (eq.trans (reference_candidate _ _ _).symm))
  · contradiction

theorem solve_eq (v cs) : solve v cs = Rigid.solve v cs := by
  cases ok : checked v cs with
  | none =>
    have no : solve v cs = none := by simp [solve,ok]
    exact no.trans ((rejection v cs).mp no).symm
  | some r =>
    rw [solve,ok,Option.map_some,witness_eq ok,solve_complete (sound_checked ok).witness]

end Fresh.Interval.Rigid.Memo
