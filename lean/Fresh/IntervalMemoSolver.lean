import Fresh.IntervalMemoScan
import Fresh.IntervalRigidBounds

/-! Rebuild the memo table after each addition of invariant equations.
    Only the current closure determines what a span denotes. -/
namespace Fresh.Interval.Rigid.Memo
open Refine

structure Report where
  result : Option Result
  rounds : Nat := 0
  expanded : Nat := 0
  visits : Nat := 0
  equations : Nat := 0

def charge (p : Pass) (tail : Report) : Report :=
  ⟨tail.result,tail.rounds+1,p.store.table.length+tail.expanded,
    p.store.visits+tail.visits,p.store.pending.length+tail.equations⟩

def run (v : Labels) (ns : List I) (cs : Constraints) : Report :=
  let g := graph cs
  let p := scan v g
  if p.values.isNone then charge p {result := none}
  else
    let add := fresh ns g p.store.pending.eraseDups
    if _h : add = [] then charge p {result := some ⟨cs,p.candidate⟩}
    else charge p (run v ns (add ++ cs))
termination_by (remaining ns cs).length
decreasing_by exact decreases _h

def checked (v : Labels) (cs : Constraints) : Option Result := do
  let r ← (run v (nodes cs) cs).result
  if check v cs r.witness then some r else none

def solve (v : Labels) (cs : Constraints) := (checked v cs).map Result.witness
def infer (v : Labels) (cs : Constraints) := (checked v cs).map (fun r => normalize r.problem)

variable {v : Labels} {cs : Constraints} {ρ : Assignment} {ns : List I}

theorem valid (sat : Sat v cs ρ) :
    Valid v (graph cs) ρ (scan v (graph cs)).store.pending.eraseDups :=
  fun e h => pending_ok (g := graph cs) (closure sat) (saturated cs) e
    ((pending (g := graph cs) (closure sat) _).mp (List.mem_eraseDups.mp h))

theorem round_exact (v : Labels) (ns : List I) (cs : Constraints) (ρ) :
    Sat v (fresh ns (graph cs) (scan v (graph cs)).store.pending.eraseDups ++ cs) ρ ↔
      Sat v cs ρ := by
  refine ⟨fun h a b m => h _ _ (List.mem_append_right _ m),?_⟩
  intro sat a b mem
  rcases List.mem_append.mp mem with m | m
  · exact (valid sat _ (List.mem_filter.mp m).1).2.2
  · exact sat _ _ m

private theorem stable (sat : Sat v cs ρ) (sub : nodes cs ⊆ ns)
    (empty : fresh ns (graph cs) (scan v (graph cs)).store.pending.eraseDups = []) :
    Stable v cs := by
  intro e m
  have mem := List.mem_eraseDups.mpr ((pending (g := graph cs) (closure sat) _).mpr m)
  obtain ⟨l,r,_⟩ := valid sat _ mem
  apply Decidable.byContradiction
  intro miss
  have edge : e ∈ fresh ns (graph cs) (scan v (graph cs)).store.pending.eraseDups :=
    List.mem_filter.mpr ⟨mem,decide_eq_true ⟨miss,sub l,sub r⟩⟩
  rw [empty] at edge
  contradiction

structure Solved (v : Labels) (cs : Constraints) (r : Result) : Prop where
  witness : Sat v cs r.witness
  fixedPoint : Stable v r.problem
  same : ∀ σ, Sat v r.problem σ ↔ Sat v cs σ

theorem finish {cs : Constraints} (closed : ∀ x ∈ ns, parts x ⊆ ns) (sub : nodes cs ⊆ ns)
    (sat : Sat v cs ρ) : ∃ r, (run v ns cs).result = some r ∧ Solved v cs r := by
  have ok : Sat v (graph cs).edges ρ := closure sat
  rw [run]
  dsimp only
  simp only [finished ok,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
  split
  next nil =>
    have final := stable sat sub nil
    refine ⟨_,rfl,?_,final,fun _ => Iff.rfl⟩
    rw [candidate ok]
    exact model sat final
  next more =>
    obtain ⟨r,eq,done⟩ := finish closed (add_in closed sub) ((round_exact v ns cs ρ).mpr sat)
    exact ⟨r,eq,(round_exact _ _ _ _).mp done.witness,done.fixedPoint,
      fun σ => (done.same σ).trans (round_exact _ _ _ _)⟩
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem complete_checked (sat : Sat v cs ρ) :
    ∃ r, checked v cs = some r ∧ Solved v cs r := by
  obtain ⟨r,eq,done⟩ := finish (fun _ h => below_node h) (List.Subset.refl _) sat
  exact ⟨r,by simp [checked,eq,(check_exact _ _ _).mpr done.witness],done⟩

theorem sound_checked {r} (h : checked v cs = some r) : Solved v cs r := by
  have sat : Sat v cs r.witness := by
    unfold checked at h
    obtain ⟨s,_,m⟩ := Option.bind_eq_some_iff.mp h
    split at m
    next yes => cases m; exact (check_exact _ _ _).mp yes
    · contradiction
  obtain ⟨u,eq,done⟩ := complete_checked sat
  rw [h] at eq
  cases eq
  exact done

theorem solve_sound (h : solve v cs = some ρ) : Sat v cs ρ := by
  obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp h
  exact (sound_checked eq).witness

theorem solve_exact (v cs) : (∃ ρ, solve v cs = some ρ) ↔ ∃ ρ, Sat v cs ρ := by
  refine ⟨fun ⟨_,h⟩ => ⟨_,solve_sound h⟩,?_⟩
  rintro ⟨_,sat⟩
  obtain ⟨r,h,_⟩ := complete_checked sat
  exact ⟨r.witness,by simp [solve,h]⟩

theorem rejection (v cs) : solve v cs = none ↔ Rigid.solve v cs = none := by
  rw [← Option.not_isSome_iff_eq_none,← Option.not_isSome_iff_eq_none (o := Rigid.solve v cs),
    Option.isSome_iff_exists,Option.isSome_iff_exists,solve_exact,Rigid.solve_exact]

theorem table_exact {out} (h : infer v cs = some out) (σ) : Sat v out σ ↔ Sat v cs σ := by
  obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp h
  have done := sound_checked eq
  exact (stable_exact ((done.same _).mpr done.witness) done.fixedPoint σ).trans (done.same σ)

theorem principal (v cs σ) :
    (∃ out, infer v cs = some out ∧ Sat v out σ) ↔ Sat v cs σ := by
  refine ⟨fun ⟨_,eq,h⟩ => (table_exact eq σ).mp h,fun sat => ?_⟩
  obtain ⟨r,h,_⟩ := complete_checked sat
  have eq : infer v cs = some (normalize r.problem) := by simp [infer,h]
  exact ⟨_,eq,(table_exact eq σ).mpr sat⟩

end Fresh.Interval.Rigid.Memo
