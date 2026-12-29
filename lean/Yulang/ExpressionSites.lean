/-! Sites are collected before solving. The Boolean is the eligibility
decision at that point, including the exception for an operator chain.
A representation-only site has a false bit. The same port may occur with
both bits and with several distinct source locations. -/
namespace Yulang.ExpressionSites

structure Site (Node : Type) where
  port : Nat
  eligible : Bool
  node : Node

variable {Node : Type}

def tag (port : Nat) (eligible : Bool) := port * 2 + eligible.toNat

def pack (s : Site Node) := (tag s.port s.eligible, s.node)

private theorem port (i : Nat) (b : Bool) : tag i b / 2 = i := by
  apply Nat.div_eq_of_lt_le (Nat.le_add_right (i * 2) b.toNat)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (by cases b <;> decide) _

/-- Every dispatch read sees the same order and multiplicity of sites. -/
theorem dispatch (sites : List (Site Node)) :
    (sites.map pack).map (fun p => (p.1 / 2, p.2)) =
      sites.map (fun s => (s.port, s.node)) := by
  induction sites with
  | nil => rfl
  | cons s rest ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, ih]
    exact congrArg (fun i => (i, s.node) :: rest.map (fun t => (t.port, t.node)))
      (port s.port s.eligible)

/-- One entry of the previous first-insertion table, queried at port i. -/
def insert (i : Nat) (seen : Option Node) (s : Site Node) : Option Node :=
  match seen with
  | some n => some n
  | none => if s.port = i ∧ s.eligible = true then some s.node else none

def witness (i : Nat) (sites : List (Nat × Node)) : Option Node :=
  sites.findSome? fun p => if p.1 = tag i true then some p.2 else none

private theorem keep (i : Nat) (n : Node) (sites : List (Site Node)) :
    sites.foldl (insert i) (some n) = some n := by
  induction sites with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem eligible (i j : Nat) (b : Bool) :
    tag j b = tag i true ↔ j = i ∧ b = true := by
  constructor
  · intro eq
    have h := congrArg (fun n => n / 2) eq
    change tag j b / 2 = tag i true / 2 at h
    rw [port, port] at h
    subst j
    cases b with
    | true => exact ⟨rfl, rfl⟩
    | false => exact absurd (Nat.add_left_cancel eq) (by decide : false.toNat ≠ true.toNat)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Reading only on failure gives exactly the first eligible producer. -/
theorem first (i : Nat) (sites : List (Site Node)) :
    witness i (sites.map pack) = sites.foldl (insert i) none := by
  induction sites with
  | nil => rfl
  | cons s rest ih =>
    rw [witness, List.map_cons, List.findSome?_cons, List.foldl_cons]
    by_cases h : s.port = i ∧ s.eligible = true
    · have hit : (pack s).1 = tag i true := (eligible i s.port s.eligible).mpr h
      rw [ite_eq_left hit, insert]
      dsimp only
      rw [ite_eq_left h]
      exact (keep i s.node rest).symm
    · have miss : (pack s).1 ≠ tag i true := mt (eligible i s.port s.eligible).mp h
      rw [ite_eq_right miss, insert]
      dsimp only
      rw [ite_eq_right h]
      exact ih

end Yulang.ExpressionSites
