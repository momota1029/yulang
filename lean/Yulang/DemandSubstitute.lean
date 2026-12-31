import Yulang.DemandCircuit

/-! # Substitution preserves the whole formula at each occurrence -/
namespace Yulang.Demand.Circuit

variable {α β : Type}

def eval (test : α → Bool) : Circuit α → Bool
  | .yes => true
  | .no => false
  | .atom a => test a
  | .both p q => p.eval test && q.eval test
  | .either p q => p.eval test || q.eval test

theorem eval_iff (test : α → Bool) (p : Circuit α) :
    p.eval test = true ↔ p.Holds (fun a => test a = true) := by
  induction p <;> simp_all [eval, Holds]

def subst (f : α → Circuit β) : Circuit α → Circuit β
  | .yes => .yes
  | .no => .no
  | .atom a => f a
  | .both p q => .both (p.subst f) (q.subst f)
  | .either p q => .either (p.subst f) (q.subst f)

theorem subst_iff (f : α → Circuit β) (p : Circuit α) (R : β → Prop) (S : α → Prop)
    (spec : ∀ a, (f a).Holds R ↔ S a) :
    (p.subst f).Holds R ↔ p.Holds S := by
  induction p <;> simp_all only [subst, Holds]

/-- Thread a shared allowance through a partial substitution. A failed
translation has no logical meaning and leaves the original goal intact. -/
def expand (f : α → Nat → Option (Circuit β × Nat)) :
    Circuit α → Nat → Option (Circuit β × Nat)
  | .yes, n => some (.yes, n)
  | .no, n => some (.no, n)
  | .atom a, n => f a n
  | .both p q, n => do
    let (l, m) ← p.expand f n
    let (r, k) ← q.expand f m
    return (.both l r, k)
  | .either p q, n => do
    let (l, m) ← p.expand f n
    let (r, k) ← q.expand f m
    return (.either l r, k)

theorem expand_iff {f : α → Nat → Option (Circuit β × Nat)}
    (R : β → Prop) (S : α → Prop)
    (spec : ∀ a i b j, f a i = some (b, j) → (b.Holds R ↔ S a))
    {p : Circuit α} {q : Circuit β} {n rest : Nat} (r : p.expand f n = some (q, rest)) :
    q.Holds R ↔ p.Holds S := by
  induction p generalizing n rest q with
  | yes | no => simp [expand] at r; rw [← r.1]; rfl
  | atom a => exact spec a n q rest r
  | both _ _ ip iq | either _ _ ip iq =>
    simp only [expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨l, m, left, r, k, right, rfl, rfl⟩ := r
    simp only [Holds, ip left, iq right]

theorem expand_budget {f : α → Nat → Option (Circuit β × Nat)}
    (spend : ∀ a i b j, f a i = some (b, j) → j ≤ i)
    {p : Circuit α} {q : Circuit β} {n rest : Nat} (r : p.expand f n = some (q, rest)) :
    rest ≤ n := by
  induction p generalizing n rest q with
  | yes | no => simp [expand] at r; exact Nat.le_of_eq r.2.symm
  | atom a => exact spend a n q rest r
  | both _ _ ip iq | either _ _ ip iq =>
    simp only [expand, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at r
    obtain ⟨l, m, left, r, k, right, rfl, rfl⟩ := r
    exact Nat.le_trans (iq right) (ip left)

end Yulang.Demand.Circuit
