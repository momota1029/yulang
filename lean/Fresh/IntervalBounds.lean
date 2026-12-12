import Fresh.IntervalSolver

/-!
Expose the residual constraints as actual intervals. A bound that
mentions another variable keeps that variable's identity. No
independent choice of a point per interval is assumed.
-/
namespace Fresh.Interval
open Refine Small

def interval (out : Constraints) (i : Nat) : Span :=
  ⟨out.filterMap (fun e => if e.2 = .hole i then some e.1 else none),
   out.filterMap (fun e => if e.1 = .hole i then some e.2 else none)⟩

def Within (out : Constraints) (ρ : Assignment) :=
  ∀ i, Holds ρ i (interval out i).lo (interval out i).hi

theorem interval_lo (out i a) : a ∈ (interval out i).lo ↔ (a,.hole i) ∈ out := by
  simp [interval,List.mem_filterMap]
  exact ⟨fun ⟨_,_,m,rfl,rfl⟩ => m,fun m => ⟨_,_,m,rfl,rfl⟩⟩

theorem interval_hi (out i b) : b ∈ (interval out i).hi ↔ (.hole i,b) ∈ out := by
  simp [interval,List.mem_filterMap]

theorem within_of_sat {out ρ} (h : Satisfies out ρ) : Within out ρ := by
  intro i
  exact ⟨fun _ m => h _ _ ((interval_lo _ _ _).mp m),
    fun _ m => h _ _ ((interval_hi _ _ _).mp m)⟩

private theorem open_edge {a b : I} {ρ} (keep : residual a b = true)
    (sub : Sub (a.read ρ) (b.read ρ)) : ∃ i, a = .hole i ∨ b = .hole i := by
  rw [Small.Sub,← input_exact] at sub
  cases a <;> cases b <;> simp_all [residual,I.read,Input.test,Input.ty,accepts]

theorem only_bounds {cs out} (ok : infer cs = some out) {a b} (mem : (a,b) ∈ out) :
    ∃ i, a = .hole i ∨ b = .hole i := by
  obtain ⟨⟨σ,sat⟩,rfl⟩ := (infer_exact _ _).mp ok
  exact open_edge (List.mem_filter.mp mem).2 ((normalize_exact _ _).mpr sat _ _ mem)

theorem within_exact {cs out} (ok : infer cs = some out) (ρ) :
    Within out ρ ↔ Satisfies cs ρ := by
  have eq : Satisfies out ρ ↔ Satisfies cs ρ := by
    rw [((infer_exact _ _).mp ok).2,normalize_exact]
  rw [← eq]
  constructor
  · intro all a b mem
    obtain ⟨i,rfl|rfl⟩ := only_bounds ok mem
    · exact (all i).2 _ ((interval_hi _ _ _).mpr mem)
    · exact (all i).1 _ ((interval_lo _ _ _).mpr mem)
  · exact within_of_sat

/-- All centers use the same assignment, even for an edge between
    two variables. This quantifies over the original open constraints. -/
theorem intervals_exact (cs ρ) :
    (∃ out, infer cs = some out ∧ Within out ρ) ↔ Satisfies cs ρ := by
  constructor
  · rintro ⟨out,h,w⟩
    exact (within_exact h ρ).mp w
  · intro h
    obtain ⟨out,ok,sat⟩ := (principal _ _).mpr h
    exact ⟨out,ok,within_of_sat sat⟩

theorem add_exact {cs out} (ok : infer cs = some out) (extra ρ) :
    Satisfies (out ++ extra) ρ ↔ Satisfies (cs ++ extra) ρ := by
  rw [((infer_exact _ _).mp ok).2,append_exact,append_exact,normalize_exact]

theorem add_rejection {cs out} (ok : infer cs = some out) (extra) :
    solve (out ++ extra) = none ↔ solve (cs ++ extra) = none := by
  simp only [rejection,add_exact ok]

/-- Multiple lower bounds denote a union on the producer side.
    The center itself still ranges over Input, not arbitrary Ty. -/
def lowerType (ρ : Assignment) (lo : List I) :=
  lo.foldr (fun a t => Ty.join (a.read ρ).ty t) .never

theorem lower_exact (ρ lo t) :
    Below (lowerType ρ lo) t ↔ ∀ a ∈ lo, Below (a.read ρ).ty t := by
  induction lo with
  | nil => simp [Below,lowerType,accepts]
  | cons a lo ih =>
    rw [List.forall_mem_cons,← ih]
    change Below (.join (a.read ρ).ty (lowerType ρ lo)) t ↔ _
    constructor
    · intro h
      have both (d) (hd : accepts t d = true) :=
        Bool.and_eq_true_iff.mp (by simpa only [accepts] using h d hd :
          (accepts (a.read ρ).ty d && accepts (lowerType ρ lo) d) = true)
      exact ⟨fun d hd => (both d hd).1,fun d hd => (both d hd).2⟩
    · rintro ⟨a,b⟩ d hd
      simp only [accepts,a d hd,b d hd,Bool.and_self]

theorem holds_exact (ρ i lo hi) :
    Holds ρ i lo hi ↔ Below (lowerType ρ lo) (ρ i).ty ∧
      ∀ b ∈ hi, accepts (ρ i).ty (b.read ρ).test = true := by
  simp only [Holds,lower_exact,input_exact,Small.Sub]

theorem merge_exact (ρ i lo hi lo' hi') :
    Holds ρ i (lo ++ lo') (hi ++ hi') ↔ Holds ρ i lo hi ∧ Holds ρ i lo' hi' := by
  simp only [Holds,List.forall_mem_append]
  exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨⟨a,c⟩,b,d⟩,fun ⟨⟨a,c⟩,b,d⟩ => ⟨⟨a,b⟩,c,d⟩⟩

end Fresh.Interval
