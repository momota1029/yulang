import Fresh.IntervalComponentSolver

/-! Count generated inequalities, including each endpoint of a Within.
    Reindexing an inequality preserves its contribution to this count. -/
namespace Fresh.Interval.Scc.Program
open LetPoly (Formula move)

def repeated (p : Program) (a : Cache) :=
  conjoin (p.names.eraseDups.map fun i => (p.read a i).hide)

def count (q : Formula) := (q.clauses.flatMap Center.expand).length

theorem count_compile (q d) : (Center.compile d q.clauses).length = count q := by
  simp [count,Center.compile,Named.compile]

private theorem moved (cs : Center.System) (f) :
    ((cs.map (move f)).flatMap Center.expand).length = (cs.flatMap Center.expand).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,ih]
    cases c <;> simp [move,Center.expand]

private theorem count_join (ps : List Formula) :
    count (conjoin ps) = (ps.map count).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have add (x y : Formula) : count (x.both y) = count x + count y := by
      simp only [count,Formula.both,List.flatMap_append,List.length_append,moved]
    rw [conjoin,add,ih,List.map_cons,List.sum_cons]

private theorem count_project (cs t q) :
    count (project cs t q).hide = 2 + count (restrict cs q) := by
  simp only [count,project,Formula.hide,Formula.pull,LetPoly.signature,restrict,moved,
    List.flatMap_cons,List.length_append]
  rfl

private theorem smaller (w : Nat → Nat) (f : Nat → Bool) (xs : List Nat) :
    ((xs.filter f).map w).sum ≤ (xs.map w).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rw [List.map_cons,List.sum_cons]; exact Nat.add_le_add_left ih _
    · omega

private theorem distinct (w : Nat → Nat) (xs : List Nat) :
    xs.eraseDups.Nodup ∧ (xs.eraseDups.map w).sum ≤ (xs.map w).sum := by
  match xs with
  | [] => simp
  | i :: is =>
    rw [List.eraseDups_cons,List.nodup_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    have me : (i == i) = true := beq_iff_eq.mpr rfl
    exact ⟨⟨by
      intro e
      have bad := (List.mem_filter.mp (List.mem_eraseDups.mp e)).2
      rw [me] at bad; contradiction,(distinct w _).1⟩,
      Nat.add_le_add_left (Nat.le_trans (distinct w _).2 (smaller w _ is)) _⟩
termination_by xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

variable {p : Program} {a : Cache}

/-- One entry in the final check per component. The cache must cover
    all names, as guaranteed by the terminal pass. -/
theorem Built.leader_iff (b : p.Built a) (full : ∀ i ∈ p.names, (fetch a i).isSome = true)
    {i j} (di : i ∈ p.names) (dj : j ∈ p.names) :
    leader a i = leader a j ↔ j ∈ p.members i := by
  rw [b.leader_eq (full i di),b.leader_eq (full j dj)]
  have mem {k} (dk : k ∈ p.names) : (p.members k).headD 0 ∈ p.members k := by
    have seen := self dk
    cases eq : p.members k with
    | nil => rw [eq] at seen; contradiction
    | cons => exact List.mem_cons_self
  constructor
  · intro eq
    have m := mem di
    rw [eq] at m
    rw [← same_members m,same_members (mem dj)]
    exact self dj
  · intro m; rw [same_members m]

theorem Built.required_iff (b : p.Built a) (ρ) :
    (p.required a).Sat p.variance ρ ↔ (p.repeated a).Sat p.variance ρ := by
  simp only [b.required_exact,repeated,conjoin_exact,List.forall_mem_map,List.mem_eraseDups]

theorem required_count (p : Program) (a : Cache) :
    (p.representatives a).Nodup ∧
    count (p.required a) = ((p.representatives a).map fun i => count (p.ambient a i)).sum := by
  refine ⟨(distinct id _).1,?_⟩
  rw [required,count_join,List.map_map]; rfl

theorem Built.savings (b : p.Built a) (full : ∀ i ∈ p.names, (fetch a i).isSome = true) :
    count (p.required a) + 2*p.names.eraseDups.length ≤ count (p.repeated a) := by
  let w := fun i => count (p.ambient a i)
  have eq (i) (di : i ∈ p.names) : count (p.read a i).hide = 2 + w (leader a i) := by
    simp only [w,read,ambient,b.leader_fetch di]
    cases h : fetch a i with
    | none => have e := full i di; rw [h] at e; contradiction
    | some q => exact count_project _ _ _
  have total (xs : List Nat) (sub : xs ⊆ p.names) :
      ((xs.map (leader a)).map w).sum + 2*xs.length =
      count (conjoin (xs.map fun i => (p.read a i).hide)) := by
    rw [count_join,List.map_map]
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Function.comp_apply,
        eq i (sub List.mem_cons_self)]
      omega
  rw [(required_count p a).2,repeated,← total _ (fun _ h => List.mem_eraseDups.mp h)]
  exact Nat.add_le_add_right (distinct w _).2 _

end Fresh.Interval.Scc.Program
