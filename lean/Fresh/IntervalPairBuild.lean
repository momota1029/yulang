import Fresh.IntervalPairTask

/-! Reconstruct a model in the proof only. The decision procedure
    will compute a height certificate without evaluating this tree. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def pick (v : Labels) (g : Graph) : Nat → Span → Input
  | 0, _ => .any
  | n+1, s =>
    match s.hi with
    | .atom b :: _ => .atom b
    | .field k a :: _ =>
      .field k (pick v g n (if v k then g.span a else g.step s false))
    | .arr .. :: _ => .arr (pick v g n (g.step s true)) (pick v g n (g.step s false))
    | _ => .any

variable {v : Labels} {g : Graph} {j : I → I → Prop} {s : Span} {n : Nat}
  {k : String} {a b : I} (h : Kernel v g j)
include h

theorem Kernel.fixed_span (ok : Valid g j s) (inv : v k = true)
    (p : I.field k a ∈ s.hi) (q : b ∈ s.hi) :
    g.span (child false b) = g.span a := by
  have shape := h.high_shape ok p q
  cases b <;> simp [tag] at shape
  subst_vars
  exact span_eq h.cl (h.cl.down (h.fixed inv (ok.meet q p)) (by simp [children,child]))
    (h.cl.down (h.fixed inv (ok.meet p q)) (by simp [children,child]))

theorem Kernel.built (ok : Valid g j s) (d : Bounded v g n s) :
    Built v g s (pick v g n s) := by
  induction n generalizing s with
  | zero =>
    change s.hi = []
    cases eq : s.hi with
    | nil => rfl
    | cons x xs => exact False.elim (d (none,x) (single.mpr (by simp [eq])))
  | succ n ih =>
    rw [pick]
    cases e : s.hi with
    | nil => exact e
    | cons y ys =>
      have m : y ∈ s.hi := by simp [e]
      have force : Forces s (tag y) :=
        ⟨List.ne_nil_of_mem m,fun _ p => h.high_shape ok m p⟩
      have live := (ok.high m).2
      cases y with
      | any | hole => exact False.elim (live rfl)
      | atom => exact force
      | field k a =>
        refine ⟨force,?_⟩
        cases inv : v k <;> simp only [Bool.false_eq_true,↓reduceIte]
        · exact ih (h.step ok m rfl) (d.step h ok m rfl (by simp [inv]))
        · have mem := h.parts_in (ok.high m).1 (show a ∈ parts (.field k a) by simp [parts,self_part])
          have ready : Bounded v g n (g.span a) := by
            intro t p
            apply d (none,.field k a) (single.mpr m) t
            simpa [next,inv] using p
          intro b q
          rw [h.fixed_span ok inv m q]
          exact ih (h.valid mem) ready
      | arr a b =>
        exact ⟨force,ih (h.step ok m trivial) (d.step h ok m trivial (by simp)),
          ih (h.step ok m trivial) (d.step h ok m trivial (by simp))⟩

theorem Kernel.read (ready : ∀ x ∈ g.ns, Bounded v g n (g.span x)) (m : a ∈ g.ns) :
    Built v g (g.span a) (a.read (fun i => pick v g n (g.span (.hole i)))) := by
  have self {x} (p : x ∈ g.ns) (r : tag x ≠ .any) : x ∈ (g.span x).hi :=
    (span_hi _ _ _).mpr ⟨p,r,h.cl.refl x p⟩
  have force {x} (p : x ∈ g.ns) (r : tag x ≠ .any) : Forces (g.span x) (tag x) :=
    ⟨List.ne_nil_of_mem (self p r),fun _ q => h.high_shape (h.valid p) (self p r) q⟩
  induction a with
  | hole i => exact h.built (h.valid m) (ready _ m)
  | any =>
    change (g.span .any).hi = []
    cases eq : (g.span .any).hi with
    | nil => rfl
    | cons x xs =>
      obtain ⟨_,r,e⟩ := (span_hi g .any x).mp (by simp [eq])
      exact False.elim (r (h.top e))
  | atom => exact force m (by simp [tag])
  | field k a ih =>
    have sub := ih (h.parts_in m (by simp [parts,self_part]))
    refine ⟨force m (by simp [tag]),?_⟩
    split
    · intro u q
      rw [h.fixed_span (h.valid m) (by assumption) (self m (by simp [tag])) q]
      exact sub
    · rw [Compatible.step_span h.compatible h.cl m (neg := false) rfl]; exact sub
  | arr a b ia ib =>
    refine ⟨force m (by simp [tag]),?_,?_⟩
    · rw [Compatible.step_span h.compatible h.cl m (neg := true) trivial]
      exact ia (h.parts_in m (by simp [parts,self_part]))
    · rw [Compatible.step_span h.compatible h.cl m (neg := false) trivial]
      exact ib (h.parts_in m (by simp [parts,self_part]))

theorem Kernel.model (ready : ∀ x ∈ g.ns, Bounded v g n (g.span x))
    (within : ∀ a b, (a,b) ∈ g.edges → a ∈ g.ns ∧ b ∈ g.ns) :
    Sat v g.edges (fun i => pick v g n (g.span (.hole i))) := by
  intro a b e
  obtain ⟨l,r⟩ := within _ _ e
  exact (h.read ready l).mono (h.read ready r) (span_order h.cl e)

end Fresh.Interval.Rigid.Pair
