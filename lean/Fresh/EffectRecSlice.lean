import Fresh.EffectRecInterval

/-! Every positive membership judgment uses only finitely many
    observations of the inputs. Visible residuals need two witnesses,
    which must be combined in the same finite assignment. -/
namespace Fresh.Effect.Branch.Regular

def Below {A} (s t : Env A) := ∀ i x, s i x → t i x

theorem monotone {A} {s t : Env A} (le : Below s t) (d : Form A) (x) :
    d.read s x → d.read t x := by
  induction d generalizing x with
  | var i => exact le i x
  | plus l r a b => exact fun h => Or.imp (a _) (b _) h
  | filter f d ih => exact fun h => ⟨ih _ h.1,h.2⟩
  | strip t d ih => exact ih _
  | tagged t d ih =>
    rintro ⟨_,rfl,m⟩
    exact ⟨_,rfl,ih _ m⟩
  | visible l r a b =>
    rintro ⟨m,y,p,e⟩
    exact ⟨a _ m,y,b _ p,e⟩
  | _ => exact id

def Slice (θ : Open.Values) (s : Env Unit) := Below (finite θ) s

theorem support {s : Env Unit} (d : Form Unit) (p) (m : d.read s p) :
    ∃ θ, Slice θ s ∧ d.read (finite θ) p := by
  induction d generalizing p with
  | zero => contradiction
  | atom | bit => exact ⟨fun _ => [],by simp [Slice,Below,finite],m⟩
  | var i =>
    refine ⟨fun j => if j = i then [p] else [],?_,?_⟩
    · intro j x h
      by_cases e : j = i
      · subst j; simp [finite] at h; subst x; exact m
      · simp [finite,e] at h
    · simp [Form.read,finite]
  | plus l r a b =>
    rcases m with m|m
    · obtain ⟨θ,h,k⟩ := a p m; exact ⟨θ,h,.inl k⟩
    · obtain ⟨θ,h,k⟩ := b p m; exact ⟨θ,h,.inr k⟩
  | filter f d ih =>
    obtain ⟨θ,h,k⟩ := ih p m.1
    exact ⟨θ,h,k,m.2⟩
  | strip t d ih => exact ih _ m
  | tagged t d ih =>
    obtain ⟨x,rfl,b⟩ := m
    obtain ⟨θ,h,k⟩ := ih x b
    exact ⟨θ,h,x,rfl,k⟩
  | visible l r a b =>
    obtain ⟨m,y,n,e⟩ := m
    obtain ⟨θ,h,k⟩ := a p m
    obtain ⟨φ,g,u⟩ := b y n
    let both := fun i => θ i ++ φ i
    have left : Below (finite θ) (finite both) := fun _ _ v => List.mem_append_left _ v
    have right : Below (finite φ) (finite both) := fun _ _ v => List.mem_append_right _ v
    refine ⟨both,?_,monotone left l _ k,y,monotone right r _ u,e⟩
    exact fun i x v => (List.mem_append.mp v).elim (h i x) (g i x)

theorem finite_witness (d : Open.Ty) (s : Env Unit) (p) :
    (lower () d).read s p ↔ ∃ θ, Slice θ s ∧ p ∈ d.read θ := by
  simp only [← lower_exact]
  exact ⟨support _ _,fun ⟨_,h,m⟩ => monotone h _ _ m⟩

theorem fits_all {n} (p : Open.Plan n) (s : Env Unit) :
    simple.Fits p s ↔ ∀ θ, Slice θ s → simple.Fits p (finite θ) := by
  constructor
  · intro h θ sub t m
    have yes := ((simple.observes s t).mpr (h t m))
    exact (simple.observes _ t).mp fun x k => yes x (monotone sub _ _ k)
  · intro h t m
    apply (simple.observes ..).mp
    intro x k
    obtain ⟨θ,sub,e⟩ := support _ _ k
    exact (simple.observes _ _).mpr (h θ sub t m) x e

end Fresh.Effect.Branch.Regular
