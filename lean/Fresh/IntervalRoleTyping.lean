import Fresh.IntervalRoleSharing

/-!
Direct role typing. Each occurrence has its own assignment of local
parameters and named outputs. This judgment evaluates the signature
directly. It does not refer to the indices reserved by the allocator,
the extra result bounds, or the generated equations.
-/
namespace Fresh.Interval.Scc.Constrained.Direct
open Named (Value eval)
open Result (paramSlot assocSlot)

structure Arguments where
  params : Named.Env
  outputs : Named.Env

abbrev Assignment := Guard → Arguments

def Checks (v : Center.Declarations) (mode : Mode) (σ : Named.Env) (f : Assignment) (r : Guard) :=
  let u := eval σ r.dot.receiver
  let result := σ r.dot.site.caller
  match r.action with
  | .role i t =>
    Center.Le v (t.interpret u (f r).params (f r).outputs) result ∧
    ∀ cat, mode = some cat → cat.Covers u ∧
      ∃ j, Qualified.Only (cat.evidence.visible i u) j ∧
        ∀ k ∈ t.outputs, cat.output i u j k = some ((f r).outputs k)
  | .field k => ∀ cat, mode = some cat → cat.Covers u ∧
      ∃ t, cat.evidence.field u k = some t ∧ Center.Le v t result
  | .member _ => False

def Compatible (f : Assignment) (r t : Guard) :=
  ∀ i a b, r.action = .role i a → t.action = .role i b → r.dot.receiver = t.dot.receiver →
    ∀ k ∈ a.outputs, k ∈ b.outputs → (f r).outputs k = (f t).outputs k

def GroupChecks (g : Group) (s : Selection) (mode : Mode) (i : Nat) (σ : Named.Env) :=
  let here := fun r : Guard => r ∈ s.guards ∧ (Online.stage g s.plan).Inside i r.dot.site.caller
  ∃ f : Assignment, (∀ r, here r → Checks g.variance mode σ f r) ∧
    ∀ r t, here r → here t → Compatible f r t

def At (g : Group) (s : Selection) (mode : Mode) : Nat → Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ g.names ∧ ∃ σ : Named.Env,
      (∀ k ∈ g.captured, σ k = ρ k) ∧
      (Online.stage g s.plan).Checks i (At g s mode n) σ ∧
      GroupChecks g s mode i σ ∧ t = eval σ ((Online.stage g s.plan).ty i)

def Instance (g : Group) (s : Selection) (mode : Mode) : Context :=
  fun i ρ t => ∃ n, At g s mode n i ρ t

def Valid (g : Group) (s : Selection) (ρ : Named.Env) :=
  (Online.stage g s.plan).Closed ∧ ∀ i ∈ g.names, ∃ t, Instance g s none i ρ t

def Matches (τ : Named.Env) (f : Assignment) (r : Guard) :=
  ∀ i t, r.action = .role i t →
    (∀ k ∈ t.params, τ (paramSlot r.start k) = (f r).params k) ∧
    (∀ k ∈ t.outputs, τ (assocSlot r.start k) = (f r).outputs k)

def read (τ : Named.Env) : Assignment := fun r =>
  ⟨τ ∘ paramSlot r.start,τ ∘ assocSlot r.start⟩

theorem read_matches (τ r) : Matches τ (read τ) r := by
  intro i t _
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- Extend an environment simultaneously for all occurrences, including
    distinct occurrences of the same dot. No choice principle is needed. -/
theorem place {n rs} (layout : Layout n rs) (σ : Named.Env) (f : Assignment) :
    ∃ τ : Named.Env, (∀ k, k < n → τ k = σ k) ∧ ∀ r ∈ rs, Matches τ f r := by
  induction rs generalizing n σ with
  | nil => exact ⟨σ,fun _ _ => rfl,by simp⟩
  | cons r rs ih =>
    obtain ⟨rfl,tail⟩ := layout
    have one : ∃ γ : Named.Env, (∀ k, k < r.start → γ k = σ k) ∧ Matches γ f r := by
      cases act : r.action with
      | member | field => exact ⟨σ,fun _ _ => rfl,by simp [Matches,act]⟩
      | role i t =>
        obtain ⟨γ,same,par,out,_⟩ := t.realize .any r.start (by simp [vars])
          σ (f r).params (f r).outputs
        refine ⟨γ,fun k lt => same k (.inl lt),?_⟩
        intro j a eq
        rw [act] at eq
        cases eq; exact ⟨par,out⟩
    obtain ⟨γ,same,one⟩ := one
    obtain ⟨τ,prior,later⟩ := ih tail γ
    refine ⟨τ,fun k lt => (prior k (Nat.lt_of_lt_of_le lt (Nat.le_add_right _ _))).trans
      (same _ lt),List.forall_mem_cons.mpr ⟨?_,later⟩⟩
    intro i t act
    obtain ⟨par,out⟩ := one i t act
    rw [Guard.stop,act,width] at prior
    exact ⟨fun k m => (prior _ (Result.param_range m r.start).2).trans (par _ m),
      fun k m => (prior _ (Result.assoc_range m r.start).2).trans (out _ m)⟩

end Fresh.Interval.Scc.Constrained.Direct
