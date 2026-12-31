import Yulang.DemandPorts

/-!
# Sharing facts within a conjunction

A step may add facts justified by its own output. A conjunction can
make those facts available to its right operand, because acceptance
requires both outputs. A disjunction starts each alternative with the
original state and exports neither alternative's additions. Both walks
contribute to the work counter.
-/

namespace Yulang.Demand.Interface.Dag

variable {α β σ : Type}

def walk (step : α → σ → Option (Circuit β × σ × Nat)) :
    Circuit α → σ → Option (Circuit β × σ × Nat)
  | .yes, s => some (.yes, s, 0)
  | .no, s => some (.no, s, 0)
  | .atom x, s => step x s
  | .both p q, s => do
    let (l, u, n) ← walk step p s
    let (r, t, m) ← walk step q u
    return (l.conj r, t, n + m)
  | .either p q, s => do
    let (l, _, n) ← walk step p s
    let (r, _, m) ← walk step q s
    return (l.disj r, s, n + m)

def Correct (A : α → Prop) (B : β → Prop) (ok : σ → Prop) (source : Circuit α)
    (s : σ) (result : Option (Circuit β × σ × Nat)) : Prop :=
  ∀ q t n, result = some (q, t, n) → ok s →
    ((q.Holds B ↔ source.Holds A) ∧ (q.Holds B → ok t))

theorem walk_correct (A : α → Prop) (B : β → Prop) (ok : σ → Prop)
    (step : α → σ → Option (Circuit β × σ × Nat))
    (spec : ∀ x s, Correct A B ok (.atom x) s (step x s))
    (p : Circuit α) (s : σ) : Correct A B ok p s (walk step p s) := by
  induction p generalizing s with
  | yes | no =>
    intro q t n found hs
    cases found
    exact ⟨Iff.rfl, fun _ => hs⟩
  | atom x => exact spec x s
  | both p q left right =>
    intro z t n found hs
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    obtain ⟨first, valid⟩ := left s _ _ _ hl hs
    have second (holds : l.Holds B) := right u _ _ _ hr (valid holds)
    rw [Circuit.conj_iff, Circuit.Holds]
    constructor
    · constructor
      · exact fun ⟨x, y⟩ => ⟨first.mp x, (second x).1.mp y⟩
      · exact fun ⟨x, y⟩ => ⟨first.mpr x, (second (first.mpr x)).1.mpr y⟩
    · exact fun ⟨x, y⟩ => (second x).2 y
  | either p q left right =>
    intro z t n found hs
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    rw [Circuit.disj_iff, Circuit.Holds]
    exact ⟨or_congr (left _ _ _ _ hl hs).1 (right _ _ _ _ hr hs).1, fun _ => hs⟩

theorem walk_total (step : α → σ → Option (Circuit β × σ × Nat))
    (total : ∀ x s, ∃ q t n, step x s = some (q, t, n)) (p : Circuit α) (s : σ) :
    ∃ q t n, walk step p s = some (q, t, n) := by
  induction p generalizing s with
  | yes | no => exact ⟨_, _, _, rfl⟩
  | atom x => exact total x s
  | both p q left right =>
    obtain ⟨l, u, nl, hl⟩ := left s
    obtain ⟨r, v, nr, hr⟩ := right u
    exact ⟨l.conj r, v, nl + nr, by rw [walk, hl]; simp [hr]⟩
  | either p q left right =>
    obtain ⟨l, u, nl, hl⟩ := left s
    obtain ⟨r, v, nr, hr⟩ := right s
    exact ⟨l.disj r, s, nl + nr, by rw [walk, hl]; simp [hr]⟩

/-- A bound on successful atomic steps extends to every successful walk,
including the work on both sides of every disjunction. -/
theorem walk_work_le (step : α → σ → Option (Circuit β × σ × Nat)) (limit : Nat)
    (bound : ∀ x s q t n, step x s = some (q, t, n) → n ≤ limit)
    {p : Circuit α} {s : σ} {z : Circuit β} {t : σ} {n : Nat}
    (found : walk step p s = some (z, t, n)) : n ≤ p.atomCount * limit := by
  induction p generalizing s z t n with
  | yes | no => cases found; exact Nat.zero_le _
  | atom x => simpa only [Circuit.atomCount, Nat.one_mul] using bound x s z t n found
  | both p q left right | either p q left right =>
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      pure, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨l, u, nl, hl, r, v, nr, hr, rfl, rfl, rfl⟩ := found
    rw [Circuit.atomCount, Nat.add_mul]
    exact Nat.add_le_add (left hl) (right hr)

end Yulang.Demand.Interface.Dag
