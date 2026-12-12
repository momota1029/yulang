import Fresh.IntervalView

/-!
Read a successful residual table back as open nominal intervals.
Every endpoint comes from a subterm of the source translation. Even
the auxiliary arrow at a contravariant constructor has a preimage.
-/
namespace Fresh.Interval.Center
open Named (Term eval lower)
open Refine (I)

def reify (p : Named.Declarations) : I → Term
  | .hole i => .var i
  | .any => .any
  | .atom b => .atom b
  | .field k a => match p k with
    | .covariant => .app k (reify p a)
    | .contravariant => match a with
      | .arr x _ => .app k (reify p x)
      | _ => .any
  | .arr a b => .arr (reify p a) (reify p b)

private theorem reify_field (p k a) (h : p k = Named.Variance.covariant) :
    reify p (.field k a) = .app k (reify p a) := by cases a <;> simp [reify,h]

theorem reify_lower (p t) : reify p (lower p t) = t := by
  induction t with
  | app k a ih => cases e : p k <;> simp [reify,lower,e,ih,reify_field]
  | _ => simp_all [lower,reify]

private theorem represented (p : Named.Declarations) (t : Term) {a}
    (h : a ∈ parts (lower p t)) : ∃ u, lower p u = a := by
  induction t generalizing a with
  | app k t ih =>
    rw [lower,parts] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨.app k t,rfl⟩
    cases e : p k <;> rw [e] at m
    · exact ih m
    · simp only [parts,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
      rcases m with rfl | h | rfl
      · exact ⟨.arr t .any,rfl⟩
      · exact ih h
      · exact ⟨.any,rfl⟩
  | arr b c ib ic =>
    rw [lower,parts] at h
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨.arr b c,rfl⟩
    · exact (List.mem_append.mp m).elim ib ic
  | var i => simp [lower,parts] at h; exact ⟨.var i,h.symm⟩
  | any => simp [lower,parts] at h; exact ⟨.any,h.symm⟩
  | atom b => simp [lower,parts] at h; exact ⟨.atom b,h.symm⟩

variable {d : Declarations} {cs : System} {out : Constraints} {a b : I}

private theorem restore {p problem a} (h : a ∈ nodes (Named.compile p problem)) :
    lower p (reify p a) = a := by
  rw [nodes,List.mem_eraseDups,List.mem_flatMap] at h
  obtain ⟨e,m,part⟩ := h
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,rfl⟩ := (List.mem_append.mp part).elim (represented p x) (represented p y)
  rw [reify_lower]

theorem endpoints_exact (ok : infer d cs = some out) (m : (a,b) ∈ out) :
    lower (direction d) (reify (direction d) a) = a ∧
    lower (direction d) (reify (direction d) b) = b := by
  obtain ⟨old,h,mem⟩ := Rigid.Memo.as_reference ok
  have edge := (mem (a,b)).mp m
  obtain ⟨_,rfl⟩ := (Rigid.infer_exact _ _ _).mp h
  obtain ⟨l,r⟩ := ((saturate_iff _ _ _).mp (List.mem_filter.mp edge).1).valid
  have sub : nodes (Rigid.result (fixed d) (compile d cs)).problem ⊆ nodes (compile d cs) :=
    Rigid.run_nodes _ (fun _ h => below_node h) (List.Subset.refl _)
  exact ⟨restore (sub l),restore (sub r)⟩

structure Bounds where
  lo : List Term
  hi : List Term
  deriving Repr

def boundsAt (d : Declarations) (out : Constraints) (i : Nat) : Bounds :=
  let s := interval out i
  ⟨s.lo.map (reify (direction d)), s.hi.map (reify (direction d))⟩

def inferBounds (d : Declarations) (cs : System) : Option (Nat → Bounds) :=
  (infer d cs).map (boundsAt d)

theorem bounds_exact (ok : infer d cs = some out) (ρ : Named.Env) :
    (∀ i, Holds d ρ i (boundsAt d out i).lo (boundsAt d out i).hi) ↔ Satisfies d cs ρ := by
  rw [← compile_exact,Admits,← Rigid.Memo.within_exact ok]
  have read {a} (m : lower (direction d) (reify (direction d) a) = a) :
      encode d (eval ρ (reify (direction d) a)) = a.read (encode d ∘ ρ) := by
    rw [encode,← Named.read_encode,m]
  unfold Rigid.Within
  apply forall_congr'
  intro i
  simp only [boundsAt,Holds,List.forall_mem_map]
  apply and_congr
  · apply forall_congr'; intro a
    apply forall_congr'; intro m
    rw [← encode_exact,read (endpoints_exact ok ((interval_lo _ _ _).mp m)).1]
    rfl
  · apply forall_congr'; intro b
    apply forall_congr'; intro m
    rw [← encode_exact,read (endpoints_exact ok ((interval_hi _ _ _).mp m)).2]
    rfl

/-- Quantifies only over open nominal constraints and assignments to
    finite nominal trees. No structural witness occurs in the statement. -/
theorem inferBounds_exact (d cs ρ) :
    (∃ f, inferBounds d cs = some f ∧ ∀ i, Holds d ρ i (f i).lo (f i).hi) ↔
      Satisfies d cs ρ := by
  constructor
  · rintro ⟨f,ok,h⟩
    obtain ⟨out,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (bounds_exact run ρ).mp h
  · intro sat
    obtain ⟨out,ok⟩ := (infer_exact d cs).mpr ⟨ρ,sat⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨out,ok,rfl⟩,(bounds_exact ok ρ).mpr sat⟩

theorem inferBounds_rejection (d cs) :
    inferBounds d cs = none ↔ ¬ ∃ ρ, Satisfies d cs ρ := by
  rw [← infer_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]
  simp [inferBounds]

end Fresh.Interval.Center
