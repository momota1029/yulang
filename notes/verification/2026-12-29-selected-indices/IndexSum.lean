import Yulang.RegisterCalls

/-! Each selected index contributes either itself or its negation.
    A uniform bound covers partial sums in any grouping. -/
namespace IndexSum

def term (sub : Bool) (p : Int × Bool) : Int :=
  if p.2 then (if sub then -p.1 else p.1) else 0

def step (sub : Bool) (s : Int) (p : Int × Bool) : Int :=
  if p.2 then (if sub then s - p.1 else s + p.1) else s

theorem reduce (sub : Bool) (rows : List (Int × Bool)) (seed : Int) :
    rows.foldl (step sub) seed = seed + (rows.map (term sub)).sum := by
  induction rows generalizing seed with
  | nil => simp
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    cases sub <;> cases h : p.2 <;> simp [step, term, h] <;> omega

theorem total (sub : Bool) (rows : List (Int × Bool)) (bound : Int)
    (ok : ∀ p ∈ rows, -bound ≤ p.1 ∧ p.1 ≤ bound) :
    -(rows.length * bound) ≤ (rows.map (term sub)).sum ∧
    (rows.map (term sub)).sum ≤ rows.length * bound := by
  induction rows with
  | nil => simp
  | cons p rest ih =>
    have one := ok p (by simp)
    have tail := ih (fun x h => ok x (by simp [h]))
    have single : -bound ≤ term sub p ∧ term sub p ≤ bound := by
      cases sub <;> cases h : p.2 <;> simp [term, h] <;> omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

theorem within (lo hi seed bound : Int) (n : Nat) (sub : Bool) (rows : List (Int × Bool))
    (h : rows.length ≤ n) (nonneg : 0 ≤ bound)
    (ok : ∀ p ∈ rows, -bound ≤ p.1 ∧ p.1 ≤ bound)
    (fits : lo ≤ seed - n * bound ∧ seed + n * bound ≤ hi) :
    lo ≤ rows.foldl (step sub) seed ∧ rows.foldl (step sub) seed ≤ hi := by
  have t := total sub rows bound ok
  have le := Int.mul_le_mul_of_nonneg_right
    (show (rows.length : Int) ≤ n by omega) nonneg
  rw [reduce]
  omega

#print axioms reduce
#print axioms total
#print axioms within
end IndexSum
