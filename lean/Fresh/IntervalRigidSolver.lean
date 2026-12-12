import Fresh.IntervalRigidModel

/-!
Iterate on the fixed universe of original subterms. A round adds only
equations forced by all solutions, or finishes with a candidate. The
final check always runs on the original problem.
-/
namespace Fresh.Interval.Rigid
open Refine

def fresh (ns : List I) (g : Graph) (pending : Constraints) :=
  pending.filter fun e => decide (e ∉ g.edges ∧ e.1 ∈ ns ∧ e.2 ∈ ns)

def remaining (ns : List I) (cs : Constraints) :=
  (ns.flatMap fun a => ns.map (a,·)).filter fun e => decide (e ∉ cs)

variable {cs es : Constraints} {ns : List I} {v : Labels} {ρ : Assignment}

theorem decreases (h : fresh ns (graph cs) es ≠ []) :
    (remaining ns (fresh ns (graph cs) es ++ cs)).length < (remaining ns cs).length := by
  let add := fresh ns (graph cs) es
  have eq : remaining ns (add ++ cs) = (remaining ns cs).filter (fun e => decide (e ∉ add)) := by
    rw [remaining,remaining,List.filter_filter]
    apply List.filter_congr
    intro e _
    simp [Bool.and_comm]
  rw [eq]
  obtain ⟨⟨a,b⟩,m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨new,l,r⟩ := of_decide_eq_true (List.mem_filter.mp m).2
  have mem : (a,b) ∈ remaining ns cs :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,l,List.mem_map.mpr ⟨b,r,rfl⟩⟩,
      decide_eq_true (fun h => new (kept cs h))⟩
  exact List.length_filter_lt_length_iff_exists.mpr ⟨(a,b),mem,by simp [add,m]⟩

structure Result where
  problem : Constraints
  witness : Assignment

def run (v : Labels) (ns : List I) (cs : Constraints) : Result :=
  let g := graph cs
  let r := scan v g
  let add := fresh ns g r.pending
  if _h : add = [] then ⟨cs,r.candidate⟩
  else run v ns (add ++ cs)
termination_by (remaining ns cs).length
decreasing_by exact decreases _h

private theorem add_in (closed : ∀ x ∈ ns, parts x ⊆ ns) (sub : nodes cs ⊆ ns) :
    nodes (fresh ns (graph cs) es ++ cs) ⊆ ns := by
  intro a mem
  rw [nodes,List.mem_eraseDups,List.mem_flatMap] at mem
  obtain ⟨⟨x,y⟩,edge,part⟩ := mem
  rcases List.mem_append.mp edge with m | m
  · obtain ⟨_,l,r⟩ := of_decide_eq_true (List.mem_filter.mp m).2
    exact (List.mem_append.mp part).elim (fun p => closed _ l p) (fun p => closed _ r p)
  · exact sub (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(x,y),m,part⟩))

def Stable (v : Labels) (cs : Constraints) :=
  (scan v (graph cs)).pending ⊆ (graph cs).edges

private theorem finish {cs : Constraints} (closed : ∀ x ∈ ns, parts x ⊆ ns) (sub : nodes cs ⊆ ns) :
    (Sat v (run v ns cs).problem ρ ↔ Sat v cs ρ) ∧
    (Sat v cs ρ → Stable v (run v ns cs).problem ∧ Sat v cs (run v ns cs).witness) := by
  have valid (sat : Sat v cs ρ) : Valid v (graph cs) ρ (scan v (graph cs)).pending :=
    pending_ok (closure sat) (saturated cs)
  rw [run]
  split
  · rename_i empty
    refine ⟨Iff.rfl,fun sat => ?_⟩
    have stable : Stable v cs := by
      intro e m
      apply Decidable.byContradiction
      intro no
      obtain ⟨l,r,_⟩ := valid sat _ m
      have h : e ∈ fresh ns (graph cs) (scan v (graph cs)).pending :=
        List.mem_filter.mpr ⟨m,decide_eq_true ⟨no,sub l,sub r⟩⟩
      rw [empty] at h; contradiction
    exact ⟨stable,model sat stable⟩
  · let add := fresh ns (graph cs) (scan v (graph cs)).pending
    have eq (σ) : Sat v (add ++ cs) σ ↔ Sat v cs σ := by
      refine ⟨fun h a b m => h _ _ (List.mem_append_right _ m),?_⟩
      intro sat a b mem
      rcases List.mem_append.mp mem with m | m
      · exact (pending_ok (g := graph cs) (closure sat) (saturated cs) _
          (List.mem_filter.mp m).1).2.2
      · exact sat _ _ m
    have ih := finish (cs := add ++ cs) closed (add_in closed sub)
    refine ⟨ih.1.trans (eq ρ),fun sat => ?_⟩
    obtain ⟨stable,ok⟩ := ih.2 ((eq _).mpr sat)
    exact ⟨stable,(eq _).mp ok⟩
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

def result (v : Labels) (cs : Constraints) := run v (nodes cs) cs

theorem run_nodes {cs : Constraints} (v : Labels) (closed : ∀ x ∈ ns, parts x ⊆ ns)
    (sub : nodes cs ⊆ ns) : nodes (run v ns cs).problem ⊆ ns := by
  rw [run]
  split
  · exact sub
  · exact run_nodes v closed (add_in closed sub)
termination_by (remaining ns cs).length
decreasing_by exact decreases (by assumption)

theorem result_exact (v cs ρ) :
    Sat v (result v cs).problem ρ ↔ Sat v cs ρ :=
  (finish (fun _ h => below_node h) (List.Subset.refl _)).1

theorem result_ok (sat : Sat v cs ρ) :
    Stable v (result v cs).problem ∧ Sat v cs (result v cs).witness :=
  (finish (fun _ h => below_node h) (List.Subset.refl _)).2 sat

def check (v : Labels) (cs : Constraints) (ρ : Assignment) :=
  cs.all fun (a,b) => test v (a.read ρ) (b.read ρ)

theorem check_exact (v cs ρ) : check v cs ρ = true ↔ Sat v cs ρ := by
  simp [check,Sat,Le]

def solve (v : Labels) (cs : Constraints) : Option Assignment :=
  let ρ := (result v cs).witness
  if check v cs ρ then some ρ else none

theorem solve_sound (ok : solve v cs = some ρ) : Sat v cs ρ := by
  dsimp only [solve] at ok
  split at ok
  · rename_i yes
    cases ok; exact (check_exact _ _ _).mp yes
  · contradiction

theorem solve_complete (sat : Sat v cs ρ) :
    solve v cs = some (result v cs).witness :=
  ite_eq_left ((check_exact _ _ _).mpr (result_ok sat).2)

theorem solve_exact (v cs) :
    (∃ ρ, solve v cs = some ρ) ↔ ∃ ρ, Sat v cs ρ := by
  constructor
  · rintro ⟨ρ,s⟩; exact ⟨ρ,solve_sound s⟩
  · rintro ⟨ρ,h⟩; exact ⟨_,solve_complete h⟩

end Fresh.Interval.Rigid
