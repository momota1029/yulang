import Fresh.IntervalRigidSolver

/-!
At a fixed point a comparison between invariant constructors also
has its reverse. Both child inequalities therefore survive ordinary
graph decomposition, even when the child itself contains invariants.
-/
namespace Fresh.Interval.Rigid
open Refine Small

variable {v : Labels} {cs out : Constraints} {ρ σ : Assignment} {k : String} {a b : I}

theorem reverse_edge (ok : Sat v cs σ) (stable : Stable v cs) (inv : v k = true)
    (edge : (I.field k a,I.field k b) ∈ saturate cs) :
    (I.field k b,I.field k a) ∈ saturate cs := by
  let g := graph cs
  let x := I.field k a
  let y := I.field k b
  have cl : ClosedGraph g.ns g.edges := saturated cs
  obtain ⟨l,r⟩ := ((saturate_iff _ _ _).mp edge).valid
  have mx : x ∈ (g.span x).hi := (span_hi _ _ _).mpr ⟨l,by simp [x,tag],cl.refl x l⟩
  have my : y ∈ (g.span x).hi := (span_hi _ _ _).mpr ⟨r,by simp [y,tag],edge⟩
  have sub : (entry v g x).extra ⊆ g.edges :=
    fun _ h => stable ((pending_iff _ _ _).mpr ⟨x,l,h⟩)
  cases eq : (g.span x).hi with
  | nil => rw [eq] at mx; contradiction
  | cons u us =>
    have first : u ∈ (g.span x).hi := by simp [eq]
    have shape := ((root (g := g) (closure ok) x).weak.upper first).1
    have m := (span_hi _ _ _).mp first
    have joined (w) (mem : w ∈ us) : (w,u) ∈ g.edges ∧ (u,w) ∈ g.edges := by
      cases u <;> simp [head,x,I.read,tag] at shape
      subst_vars
      rw [entry,walk,ite_eq_right (by simp),eq] at sub
      simp only [inv,↓reduceIte] at sub
      exact ⟨sub (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,mem,by simp⟩)),
        sub (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,mem,by simp⟩))⟩
    rw [eq] at mx my
    have back (z) (h : z ∈ u::us) : (z,u) ∈ g.edges ∧ (u,z) ∈ g.edges := by
      rcases List.mem_cons.mp h with rfl | mem
      · exact ⟨cl.refl _ m.1,cl.refl _ m.1⟩
      · exact joined _ mem
    exact cl.trans (back y my).1 (back x mx).2

private theorem recover (ok : Sat v cs σ) (stable : Stable v cs)
    (sat : Sat v (normalize cs) ρ) (a b : I) (m : (a,b) ∈ saturate cs) :
    Le v (a.read ρ) (b.read ρ) := by
  have keep {a b} (m : (a,b) ∈ saturate cs) (yes : residual a b = true) :
      Le v (a.read ρ) (b.read ρ) := sat a b (List.mem_filter.mpr ⟨m,yes⟩)
  have cl := saturated cs
  fun_cases splitEdge a b with
  | case1 => simp [Le,test,I.read]
  | case2 x k y =>
    have fwd := recover ok stable sat x y (cl.down m (by simp [children]))
    rw [I.read,I.read,field]
    refine ⟨rfl,?_⟩
    split
    · rename_i inv
      have rev := reverse_edge ok stable inv m
      exact antisymm fwd (recover ok stable sat y x (cl.down rev (by simp [children])))
    · exact fwd
  | case3 k x l y ne => exact keep m (by simp [residual,ne])
  | case4 a b c d =>
    exact (arrow _ _ _ _ _).mpr ⟨recover ok stable sat c a (cl.down m (by simp [children])),
      recover ok stable sat b d (cl.down m (by simp [children]))⟩
  | case5 =>
    by_cases eq : a = b
    · subst b; exact refl _ _
    · apply keep m
      rw [residual] <;> first | assumption | exact bne_iff_ne.mpr eq
termination_by sizeOf a + sizeOf b
decreasing_by all_goals simp_wf; simp_all only [I.field.sizeOf_spec,I.arr.sizeOf_spec] <;> omega

def infer (v : Labels) (cs : Constraints) : Option Constraints :=
  let r := result v cs
  if check v cs r.witness then some (normalize r.problem) else none

theorem infer_exact (v cs out) :
    infer v cs = some out ↔ (∃ ρ, Sat v cs ρ) ∧ out = normalize (result v cs).problem := by
  rw [← solve_exact]
  dsimp only [infer,solve]
  split <;> simp [eq_comm]

theorem stable_exact (ok : Sat v cs σ) (stable : Stable v cs) (ρ) :
    Sat v (normalize cs) ρ ↔ Sat v cs ρ :=
  ⟨fun sat _ _ mem => recover ok stable sat _ _ (kept _ mem),
    fun sat _ _ mem => closure sat _ _ (List.mem_filter.mp mem).1⟩

theorem table_exact (ok : infer v cs = some out) (ρ) : Sat v out ρ ↔ Sat v cs ρ := by
  obtain ⟨⟨σ,h⟩,rfl⟩ := (infer_exact _ _ _).mp ok
  rw [← result_exact v cs ρ]
  exact stable_exact ((result_exact _ _ _).mpr h) (result_ok h).1 ρ

theorem only_bounds (ok : infer v cs = some out) (m : (a,b) ∈ out) :
    ∃ i, a = .hole i ∨ b = .hole i := by
  obtain ⟨⟨σ,h⟩,rfl⟩ := (infer_exact _ _ _).mp ok
  exact Interval.only_bounds
    ((Interval.infer_exact _ _).mpr ⟨⟨σ,structural ((result_exact _ _ _).mpr h)⟩,rfl⟩) m

def Within (v : Labels) (out : Constraints) (ρ : Assignment) :=
  ∀ i, (∀ a ∈ (interval out i).lo, Le v (a.read ρ) (ρ i)) ∧
    (∀ b ∈ (interval out i).hi, Le v (ρ i) (b.read ρ))

theorem within_exact (ok : infer v cs = some out) (ρ) :
    Within v out ρ ↔ Sat v cs ρ := by
  rw [← table_exact ok ρ]
  constructor
  · intro all a b mem
    obtain ⟨i,rfl|rfl⟩ := only_bounds ok mem
    · exact (all i).2 _ ((interval_hi _ _ _).mpr mem)
    · exact (all i).1 _ ((interval_lo _ _ _).mpr mem)
  · intro sat i
    exact ⟨fun _ m => sat _ _ ((interval_lo _ _ _).mp m),
      fun _ m => sat _ _ ((interval_hi _ _ _).mp m)⟩

theorem add_exact (ok : infer v cs = some out) (extra ρ) :
    Sat v (out ++ extra) ρ ↔ Sat v (cs ++ extra) ρ := by
  have both (xs ys) : Sat v (xs ++ ys) ρ ↔ Sat v xs ρ ∧ Sat v ys ρ :=
    ⟨fun h => ⟨fun _ _ m => h _ _ (List.mem_append_left _ m),
      fun _ _ m => h _ _ (List.mem_append_right _ m)⟩,
      fun ⟨l,r⟩ a b m => (List.mem_append.mp m).elim (l a b) (r a b)⟩
  rw [both,both,table_exact ok]

end Fresh.Interval.Rigid
