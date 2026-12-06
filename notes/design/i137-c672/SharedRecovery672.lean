namespace Dots.I137.C672.Recovery

structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

structure Site where
  owner : Nat
  anchor : Span
  deriving DecidableEq, Repr

structure Recovery where
  owner : Option Nat
  span : Span
  deriving DecidableEq, Repr

structure Projection where
  liveProduct : Nat
  facts : List Recovery
  deriving DecidableEq, Repr

def Touch (a b : Span) : Prop :=
  (b.lo = b.hi ∧ a.lo ≤ b.lo ∧ b.lo ≤ a.hi) ∨
  (b.lo < b.hi ∧ b.lo < a.hi ∧ a.lo < b.hi)

instance (a b : Span) : Decidable (Touch a b) := by
  unfold Touch; infer_instance

def Interferes (s : Site) (r : Recovery) : Prop :=
  r.owner = some s.owner ∨ Touch s.anchor r.span

instance (s : Site) (r : Recovery) : Decidable (Interferes s r) := by
  unfold Interferes; infer_instance

def clean (s : Site) (rs : List Recovery) : Bool :=
  rs.all fun r => !decide (Interferes s r)

def observe (expected : Nat) (site : Site) (projection : Option Projection) : Option Bool := do
  let p ← projection
  if p.liveProduct = expected then some (clean site p.facts) else none

def observeMany (expected : Nat) (sites : List Site) (p : Option Projection) : List (Option Bool) :=
  sites.map fun s => observe expected s p

def acquireIfNeeded (expected : Nat) (sites : List Site) (read : IO (Option Projection)) :
    IO (List (Option Bool)) :=
  match sites with
  | [] => pure []
  | _::_ => do
    let p ← read
    pure (observeMany expected sites p)

theorem clean_exact (s : Site) (rs : List Recovery) :
    clean s rs = true ↔ ∀ r ∈ rs, ¬ Interferes s r := by
  simp [clean,List.all_eq_true]

theorem observed_clean_exact (b : Nat) (s : Site) (p : Option Projection) :
    observe b s p = some true ↔ ∃ got, p = some got ∧ got.liveProduct = b ∧
      ∀ r ∈ got.facts, ¬ Interferes s r := by
  cases p with
  | none => simp [observe]
  | some p =>
    by_cases h : p.liveProduct = b <;> simp [observe,h,clean_exact]

theorem observed_unclean_exact (b : Nat) (s : Site) (p : Option Projection) :
    observe b s p = some false ↔ ∃ got, p = some got ∧ got.liveProduct = b ∧
      ∃ r ∈ got.facts, Interferes s r := by
  classical
  cases p with
  | none => simp [observe]
  | some p =>
    have e : clean s p.facts = false ↔ ∃ r ∈ p.facts, Interferes s r := by
      rw [← Bool.not_eq_true,clean_exact]
      simp [Classical.not_forall,Classical.not_imp]
    by_cases h : p.liveProduct = b <;> simp [observe,h,e]

theorem unavailability_is_not_an_empty_certified_projection (b : Nat) (s : Site)
    (p : Option Projection) :
    observe b s p = none ↔ p = none ∨ ∃ got, p = some got ∧ got.liveProduct ≠ b := by
  cases p with
  | none => simp [observe]
  | some p =>
    by_cases h : p.liveProduct = b <;> simp [observe,h]

theorem no_nonempty_proposal_needs_no_recovery_read (b : Nat) (read : IO (Option Projection)) :
    acquireIfNeeded b [] read = pure [] := rfl

theorem separately_scoped_queries_share_one_recovery_projection
    (b : Nat) (s : Site) (ss : List Site) (read : IO (Option Projection)) :
    acquireIfNeeded b (s::ss) read = (do let p ← read; pure (observeMany b (s::ss) p)) := rfl

theorem appending_recoveries_cannot_make_an_interfering_site_clean
    (b : Nat) (s : Site) (p : Projection) (more : List Recovery)
    (now : observe b s (some {p with facts := p.facts ++ more}) = some true) :
    observe b s (some p) = some true := by
  obtain ⟨q,eq,bound,clean⟩ := (observed_clean_exact _ _ _).mp now
  cases eq
  simp only at bound clean
  exact (observed_clean_exact _ _ _).mpr ⟨p,rfl,bound,fun r mem => clean r (List.mem_append_left _ mem)⟩

theorem zero_width_recovery_at_either_endpoint_refuses_the_owner
    (s : Site) (good : s.anchor.lo ≤ s.anchor.hi) :
    Interferes s ⟨none,⟨s.anchor.lo,s.anchor.lo⟩⟩ ∧
    Interferes s ⟨none,⟨s.anchor.hi,s.anchor.hi⟩⟩ :=
  ⟨Or.inr (Or.inl ⟨rfl,Nat.le_refl _,good⟩),Or.inr (Or.inl ⟨rfl,good,Nat.le_refl _⟩)⟩

#print axioms clean_exact
#print axioms observed_clean_exact
#print axioms observed_unclean_exact
#print axioms unavailability_is_not_an_empty_certified_projection
#print axioms no_nonempty_proposal_needs_no_recovery_read
#print axioms separately_scoped_queries_share_one_recovery_projection
#print axioms appending_recoveries_cannot_make_an_interfering_site_clean
#print axioms zero_width_recovery_at_either_endpoint_refuses_the_owner

end Dots.I137.C672.Recovery
