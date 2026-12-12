import Fresh.IntervalBuild

/-!
Ordered states yield ordered types, and assembling an explicit subterm
agrees with reading that subterm under the candidate assignment.
-/
namespace Fresh.Interval
open Refine Small

variable {g : Graph} {s t : Span} {x y : Input}

private theorem Built.forces (built : Built g s x) (active : s.hi ≠ []) : Forces s (head x) := by
  cases x with
  | any => exact False.elim (active built)
  | atom => exact built
  | field | arr => exact built.1

private theorem Built.active (built : Built g s x) (live : x ≠ .any) : s.hi ≠ [] := by
  cases x with
  | any => contradiction
  | atom => exact built.1
  | field | arr => exact built.1.1

theorem Built.mono {s t : Span} {x y : Input} (l : Built g s x) (r : Built g t y)
    (inc : Ordered s t) : Sub x y := by
  by_cases live : y = .any
  · subst y; exact sub_any _
  have active := r.active live
  obtain ⟨u,mem⟩ := List.exists_mem_of_ne_nil _ active
  have inner := inc.2 mem
  have shape : head x = head y :=
    ((l.forces (fun e => by rw [e] at inner; contradiction)).2 u inner).symm.trans
      ((r.forces active).2 u mem)
  cases x <;> cases y <;> simp [head] at shape live
  · subst_vars; exact .refl _
  · exact (sub_field _ _ _ _).mpr ⟨shape,Built.mono l.2 r.2 (step_order g inc).1⟩
  · exact (sub_arr _ _ _ _).mpr ⟨Built.mono r.2.1 l.2.1 (step_order g inc).2,
      Built.mono l.2.2 r.2.2 (step_order g inc).1⟩
termination_by sizeOf x + sizeOf y
decreasing_by all_goals simp_wf; simp_all only [Input.arr.sizeOf_spec, Input.field.sizeOf_spec] <;> omega

variable {cs : Constraints} {ρ : Assignment}

theorem candidate_built (ok : Satisfies g.edges ρ) {i} (mem : I.hole i ∈ g.ns) :
    Built g (g.span (.hole i)) (g.candidate i) := by
  rw [lookup_entry mem]
  exact build_ok ok (span_fits ok _) (span_possible _ _) [] (by simp)

private theorem forced_at (ok : Satisfies g.edges ρ) (cl : ClosedGraph g.ns g.edges)
    {a} (m : a ∈ g.ns) (live : tag a ≠ .any) : Forces (g.span a) (tag a) := by
  have mem := (span_hi g a a).mpr ⟨m,live,cl.refl a m⟩
  rw [← (rigid_tag ρ live).1]
  exact (span_fits ok a).forces (fun eq => by rw [eq] at mem; contradiction)

theorem read_built (ok : Satisfies (saturate cs) ρ) {a : I} (m : a ∈ nodes cs) :
    Built (graph cs) ((graph cs).span a) (a.read (graph cs).candidate) := by
  let G := graph cs
  have sat : Satisfies G.edges ρ := ok
  have cl : ClosedGraph G.ns G.edges := saturated cs
  induction a with
  | hole i => exact candidate_built sat m
  | any =>
    change (G.span .any).hi = []
    cases eq : (G.span .any).hi with
    | nil => rfl
    | cons b bs =>
      have mem : b ∈ (G.span .any).hi := by rw [eq]; simp
      exact False.elim (((span_fits sat .any).upper mem).2 rfl)
  | atom b => exact forced_at sat cl m (by simp [tag])
  | field k a ia =>
    refine ⟨forced_at sat cl m (by simp [tag]),?_⟩
    rw [step_span sat cl m (neg := false) rfl]
    exact ia (below_node m (by simp [parts,self_part]))
  | arr a b ia ib =>
    refine ⟨forced_at sat cl m (by simp [tag]),?_,?_⟩
    · rw [step_span sat cl m (neg := true) trivial]
      exact ia (below_node m (by simp [parts,self_part]))
    · rw [step_span sat cl m (neg := false) trivial]
      exact ib (below_node m (by simp [parts,self_part]))

theorem model (ok : Satisfies cs ρ) : Satisfies cs (graph cs).candidate := by
  have sat := (saturate_exact cs ρ).mpr ok
  intro a b mem
  obtain ⟨ma,mb⟩ := endpoints mem
  exact (read_built sat ma).mono (read_built sat mb)
    (span_order (g := graph cs) (saturated cs) (kept cs mem))

end Fresh.Interval
