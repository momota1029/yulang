import Fresh.EffectRecStructural

/-! Each state carries an optional structural requirement for terminal
    values. An edge specifies the successor state for one allowed tag. -/
namespace Fresh.Effect.Branch.Regular.Structural

structure Target (n : Nat) where
  terminal : Nat → Option (Ground n)
  edges : List (Nat × String × Nat)
  openTail : Nat → Bool := fun _ => false

namespace Target
variable {n : Nat} (d : Target n)

def permits (q : Nat) (t : String) :=
  d.openTail q || d.edges.any fun e => decide (e.1 = q ∧ e.2.1 = t)

def localRule (q : Nat) : Symbol (Ground n) → Prop
  | .edge t _ => d.permits q t = true
  | h => ∃ b, d.terminal q = some b ∧ Subtype (scalar h) b

def test (q : Nat) : Symbol (Ground n) → Bool
  | .edge t _ => d.permits q t
  | h => (d.terminal q).any (check (scalar h))

def demand : Demand (Ground n) Nat where
  localOK := d.localRule
  test := d.test
  edges := d.edges
  exact q h := by
    cases h <;> simp [test,localRule,Option.any_eq_true,check_exact]

theorem tagged (q t x) :
    d.demand.Allows q (.tag t x) ↔ d.permits q t = true ∧
      ∀ r, (q,t,r) ∈ d.edges → d.demand.Allows r x := Iff.rfl

theorem terminal_exact (q b) (bound : d.terminal q = some b) (s : Env (Ground n)) (a) :
    (∀ x, (payload a).read s x → d.demand.Allows q x) ↔ Subtype a b := by
  rw [← payload_exact s]
  have leaf (x) (m : (payload a).read s x) : label x = none := by
    induction a with
    | bottom => contradiction
    | union l r u v => exact Or.elim m u v
    | base a => cases a <;> simp [payload,Form.read] at m <;> first
      | subst x; rfl
      | rcases m with rfl|rfl <;> rfl
    | _ => simp [payload,Form.read] at m; subst x; rfl
  apply forall_congr'
  intro x
  apply forall_congr'
  intro m
  have h := leaf x m
  cases x with
  | tag => contradiction
  | _ => simp [Demand.Allows,demand,localRule,bound,symbol]

def bare (b : Ground n) : Target n := ⟨fun _ => some b,[],fun _ => false⟩

theorem bare_exact (b : Ground n) (q x) :
    (bare b).demand.Allows q x ↔ label x = none ∧ Subtype (scalar (symbol x)) b := by
  cases x <;> simp [Demand.Allows,demand,localRule,bare,permits,symbol,label]

def single (t : String) (b : Ground n) : Target n :=
  ⟨fun q => if q = 1 then some b else none,[(0,t,1)],fun _ => false⟩

theorem single_tag (t : String) (b : Ground n) (x) :
    (single t b).demand.Allows 0 (.tag t x) ↔ (single t b).demand.Allows 1 x := by
  rw [tagged]
  simp [permits,single]

theorem joint (t : String) (a b c : Ground n) (s) :
    (∀ x, (Form.tagged t (.plus (payload a) (payload b))).read s x →
      (single t c).demand.Allows 0 x) ↔ Subtype a c ∧ Subtype b c := by
  have ok (z) := (single t c).terminal_exact 1 c rfl s z
  rw [← ok a,← ok b]
  constructor
  · exact fun h =>
      ⟨fun x m => (single_tag ..).mp (h _ ⟨x,rfl,.inl m⟩),
       fun x m => (single_tag ..).mp (h _ ⟨x,rfl,.inr m⟩)⟩
  · rintro ⟨l,r⟩ _ ⟨x,rfl,h⟩
    exact (single_tag ..).mpr (Or.elim h (l x) (r x))

end Target
end Fresh.Effect.Branch.Regular.Structural
