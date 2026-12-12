import Fresh.IntervalRigid

/-!
Follow simultaneous upper bounds, including bounds that meet only
inside an arrow or a covariant constructor. At an invariant label all
rigid uppers must denote the same type. Record those equations and
follow the actual argument of one of them.
-/
namespace Fresh.Interval.Rigid
open Refine Small

structure Draft where
  val : Input
  extra : Constraints := []

def equate (u : I) (us : List I) : Constraints :=
  us.flatMap fun w => [(u,w),(w,u)]

def walk (v : Labels) (g : Graph) (seen : List Span) (s : Span) (_m : s ∈ g.space) : Draft :=
  if s ∈ seen then { val := .any } else
  match s.hi with
  | .atom b :: _ => { val := .atom b }
  | .field k a :: us =>
    if v k then
      let t := walk v g (s::seen) (g.span a) (span_possible _ _)
      ⟨.field k t.val, equate (.field k a) us ++ t.extra⟩
    else
      let t := walk v g (s::seen) (g.step s false) (step_possible _ _ _)
      ⟨.field k t.val,t.extra⟩
  | .arr .. :: _ =>
    let a := walk v g (s::seen) (g.step s true) (step_possible _ _ _)
    let b := walk v g (s::seen) (g.step s false) (step_possible _ _ _)
    ⟨.arr a.val b.val,a.extra ++ b.extra⟩
  | _ => { val := .any }
termination_by (g.remaining seen).length
decreasing_by all_goals exact Graph.decrease _m (by assumption)

def Fits (v : Labels) (ρ : Assignment) (g : Graph) (s : Span) (x : Input) :=
  (∀ a ∈ s.lo, tag a ≠ .any ∧ Le v (a.read ρ) x) ∧
  (∀ b ∈ s.hi, b ∈ g.ns ∧ tag b ≠ .any ∧ Le v x (b.read ρ))

variable {v : Labels} {g : Graph} {ρ : Assignment} {s : Span} {x : Input} {a b : I}

theorem Fits.weak (fit : Fits v ρ g s x) : Interval.Fits ρ s x :=
  ⟨fun _ h => ⟨(fit.1 _ h).1,forget (fit.1 _ h).2⟩,
   fun _ h => ⟨(fit.2 _ h).2.1,forget (fit.2 _ h).2.2⟩⟩

theorem root (ok : Sat v g.edges ρ) (a) : Fits v ρ g (g.span a) (a.read ρ) := by
  simp only [Fits,span_lo,span_hi]
  exact ⟨fun _ ⟨_,r,h⟩ => ⟨r,ok _ _ h⟩,fun _ ⟨m,r,h⟩ => ⟨m,r,ok _ _ h⟩⟩

private theorem read_child (ρ) (ne : tag a ≠ .any) (dir) :
    (child dir a).read ρ = if dir then arg (a.read ρ) else out (a.read ρ) := by
  cases a <;> cases dir <;> simp_all [tag,child,I.read,out,arg]

theorem Fits.step (ok : Sat v g.edges ρ) (fit : Fits v ρ g s x) (ne : x ≠ .any) :
    Fits v ρ g (g.step s false) (out x) ∧ Fits v ρ g (g.step s true) (arg x) := by
  simp only [Fits,Graph.step,List.mem_filter,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,↓reduceIte,Bool.false_eq_true]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro l ⟨_,r,u,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.1 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,trans sub (align_le h ne).2.1⟩
  · rintro u ⟨m,r,l,mem,e⟩
    obtain ⟨_,rigid,h⟩ := fit.2 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨m,r,trans (align_le h (rigid_tag ρ rigid).2).2.1 sub⟩
  · rintro l ⟨_,r,u,mem,e⟩
    obtain ⟨_,rigid,h⟩ := fit.2 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,trans sub (align_le h (rigid_tag ρ rigid).2).2.2⟩
  · rintro u ⟨m,r,l,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.1 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨m,r,trans (align_le h ne).2.2 sub⟩

/-- Once the extra edges are present, every upper, including those
    other than the first, must yield this very same child. -/
def Built (v : Labels) (g : Graph) (s : Span) : Input → Prop
  | .any => s.hi = []
  | .atom b => Forces s (.atom b)
  | .field k x => Forces s (.field k .any) ∧
    (if v k then ∀ u ∈ s.hi, Built v g (g.span (child false u)) x
     else Built v g (g.step s false) x)
  | .arr a b => Forces s (.arr .any .any) ∧
    Built v g (g.step s true) a ∧ Built v g (g.step s false) b

private instance (s : Span) (h : Input) : Decidable (Forces s h) := by
  unfold Forces
  infer_instance

private instance builtDec (v : Labels) (g : Graph) (s : Span) (x : Input) :
    Decidable (Built v g s x) := by
  match x with
  | .any | .atom _ => unfold Built; infer_instance
  | .field k t =>
    rw [Built]
    letI := builtDec v g (g.step s false) t
    letI : ∀ u : I, Decidable (Built v g (g.span (child false u)) t) :=
      fun u => builtDec v g (g.span (child false u)) t
    infer_instance
  | .arr a b =>
    rw [Built]
    letI := builtDec v g (g.step s true) a
    letI := builtDec v g (g.step s false) b
    infer_instance
termination_by structural x

def Valid (v : Labels) (g : Graph) (ρ : Assignment) (es : Constraints) :=
  ∀ e ∈ es, e.1 ∈ g.ns ∧ e.2 ∈ g.ns ∧ Le v (e.1.read ρ) (e.2.read ρ)

def Correct (v : Labels) (g : Graph) (ρ : Assignment) (s : Span) (r : Draft) :=
  Valid v g ρ r.extra ∧ (r.extra ⊆ g.edges → Built v g s r.val)

private instance (v g ρ s r) : Decidable (Correct v g ρ s r) := by
  unfold Correct Valid
  infer_instance

theorem span_eq (cl : ClosedGraph g.ns g.edges) (l : (a,b) ∈ g.edges) (r : (b,a) ∈ g.edges) :
    g.span a = g.span b := by
  unfold Graph.span
  congr 1 <;> apply List.filter_congr <;> intro u _ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [decide_eq_true_eq] <;> apply and_congr_right <;> intro _
  · exact ⟨fun e => cl.trans e l, fun e => cl.trans e r⟩
  · exact ⟨fun e => cl.trans r e, fun e => cl.trans l e⟩

theorem Fits.fixed {k t} (fit : Fits v ρ g s (.field k t)) (inv : v k = true)
    (m : b ∈ s.hi) : b.read ρ = .field k t := by
  obtain ⟨_,rigid,h⟩ := fit.2 _ m
  have shape := (fit.weak.upper m).1
  cases b <;> simp [tag,head] at shape
  rw [I.read,field,ite_eq_left inv] at h
  simp [I.read,h.1,h.2]

private theorem sameChild (cl : ClosedGraph g.ns g.edges)
    {k a us} (eq : s.hi = I.field k a :: us) (force : Forces s (.field k .any))
    (sub : equate (.field k a) us ⊆ g.edges) {u} (m : u ∈ s.hi) :
    g.span (child false u) = g.span a := by
  have shape := force.2 _ m
  rw [eq] at m
  rcases List.mem_cons.mp m with rfl | mem
  · rfl
  have fwd := sub (List.mem_flatMap.mpr ⟨u,mem,List.mem_cons_self⟩ : (I.field k a,u) ∈ equate _ us)
  have rev := sub (List.mem_flatMap.mpr ⟨u,mem,by simp⟩ : (u,I.field k a) ∈ equate _ us)
  cases u <;> simp [tag] at shape
  subst_vars
  apply span_eq cl
  · exact cl.down rev (by simp [children,child])
  · exact cl.down fwd (by simp [children,child])

private theorem valid_append {l r} (a : Valid v g ρ l) (b : Valid v g ρ r) :
    Valid v g ρ (l ++ r) :=
  fun e m => (List.mem_append.mp m).elim (a e) (b e)

private theorem fixed_ok {k t a us r}
    (fit : Fits v ρ g s (.field k t)) (inv : v k = true)
    (cl : ClosedGraph g.ns g.edges) (eq : s.hi = I.field k a :: us)
    (desc : Correct v g ρ (g.span a) r) :
    Correct v g ρ s ⟨.field k r.val,equate (.field k a) us ++ r.extra⟩ := by
  have force := fit.weak.forces (by simp [eq])
  have first : I.field k a ∈ s.hi := by simp [eq]
  refine ⟨valid_append ?_ desc.1,fun sub => ⟨force,?_⟩⟩
  · intro e m
    obtain ⟨u,mem,h⟩ := List.mem_flatMap.mp m
    have other : u ∈ s.hi := by simp [eq,mem]
    have l := (fit.2 _ first).1
    have b := (fit.2 _ other).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · refine ⟨l,b,?_⟩
      rw [fit.fixed inv first,fit.fixed inv other]; exact refl _ _
    · refine ⟨b,l,?_⟩
      rw [fit.fixed inv first,fit.fixed inv other]; exact refl _ _
  · rw [ite_eq_left inv]
    intro u m
    rw [sameChild cl eq force (fun _ h => sub (List.mem_append_left _ h)) m]
    exact desc.2 (fun _ h => sub (List.mem_append_right _ h))

/-- Minimize the witness for each state along the active path. The
    invariant step can switch to an explicit subterm because its
    actual argument must already equal the witness's child. -/
theorem walk_ok {s : Span} {x : Input} (ok : Sat v g.edges ρ)
    (cl : ClosedGraph g.ns g.edges) (fit : Fits v ρ g s x) (m : s ∈ g.space)
    (seen : List Span)
    (avoid : ∀ t ∈ seen, ∀ y, sizeOf y ≤ sizeOf x → Fits v ρ g t y → False) :
    Correct v g ρ s (walk v g seen s m) := by
  apply Decidable.byContradiction
  intro bad
  have minimal (y : Input) (lt : sizeOf y < sizeOf x) (fy : Fits v ρ g s y) : False :=
    bad (walk_ok ok cl fy m seen (fun t ht u le => avoid t ht u (by omega)))
  have fresh : s ∉ seen := fun mem => avoid s mem x (Nat.le_refl _) fit
  have descend (t : Span) (mt : t ∈ g.space) (y : Input)
      (lt : sizeOf y < sizeOf x) (fy : Fits v ρ g t y) :
      Correct v g ρ t (walk v g (s::seen) t mt) := by
    apply walk_ok ok cl fy
    intro r hr z le fz
    rcases List.mem_cons.mp hr with rfl | h
    · exact minimal z (by omega) fz
    · exact avoid r h z (by omega) fz
  apply bad
  rw [walk,ite_eq_right fresh]
  cases eq : s.hi with
  | nil => exact ⟨by simp [Valid], fun _ => eq⟩
  | cons b bs =>
    have hb : b ∈ s.hi := by rw [eq]; exact List.mem_cons_self
    obtain ⟨same,live⟩ := fit.weak.upper hb
    have force := fit.weak.forces (by rw [eq]; simp)
    have step := fit.step ok live
    cases b <;> cases x <;> simp [head,tag] at same live
    · subst_vars; exact ⟨by simp [Valid],fun _ => force⟩
    · rename_i k a l t
      subst l
      cases inv : v k with
      | true =>
        have point := fit.fixed inv hb
        rw [I.read,Input.field.injEq] at point
        have f := root ok a
        rw [point.2] at f
        simp only [inv,↓reduceIte]
        exact fixed_ok fit inv cl eq (descend _ _ t (by simp; omega) f)
      | false =>
        have d := descend _ (step_possible _ _ _) _ (by simp [out]; omega) step.1
        simp only [inv,Bool.false_eq_true,↓reduceIte]
        refine ⟨d.1,fun sub => ⟨force,?_⟩⟩
        rw [ite_eq_right (by simp [inv])]; exact d.2 sub
    · have d := descend _ (step_possible _ _ _) _ (by simp [arg]; omega) step.2
      have c := descend _ (step_possible _ _ _) _ (by simp [out]; omega) step.1
      exact ⟨valid_append d.1 c.1,fun sub => ⟨force,
        d.2 (fun _ h => sub (List.mem_append_left _ h)),
        c.2 (fun _ h => sub (List.mem_append_right _ h))⟩⟩
termination_by sizeOf x

end Fresh.Interval.Rigid
