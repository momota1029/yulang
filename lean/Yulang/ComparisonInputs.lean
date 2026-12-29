import Fresh.Primitive
import Yulang.BranchInputs

/-!
# Reopening the operands of a primitive comparison (§3.1, §4.1)

For a resolved primitive order, the two operands must fit a common
numeric or string domain. Either may receive evidence late, including
after partial application. A missing contribution is still observable
when the caller discards the boolean.

Supplier numbers and the choice of a primitive operation are inputs to
the check. Nominal methods and calls with unresolved method dispatch
lie outside this fragment. We check the domain, leaving evaluation of
the comparison to the selected implementation.
-/
namespace Yulang.ComparisonInputs

open Fresh (Base)

def within (xs : List Base) (d : Base) := xs.all (·.below d)

def Domain (xs : List Base) : Prop :=
  within xs .float = true ∨ within xs .str = true

inductive Choice where
  | wait | reject | use (d : Base)
  deriving DecidableEq

def pick (xs : List Base) : Choice :=
  if xs.isEmpty then .wait
  else if within xs .float then .use .float
  else if within xs .str then .use .str
  else .reject

def Accept (c : Choice) (ys : List Base) : Prop :=
  match c with
  | .wait => Domain ys
  | .reject => False
  | .use d => within ys d = true

theorem residual_iff (xs ys : List Base) : Accept (pick xs) ys ↔ Domain (xs ++ ys) := by
  cases xs with
  | nil => simp [pick, Accept]
  | cons b bs =>
    have disjoint : within (b :: bs) .float = true → within (b :: bs) .str = false := by
      cases b <;> simp [within, Base.below]
    have add (d : Base) : within ((b :: bs) ++ ys) d =
        (within (b :: bs) d && within ys d) := List.all_append
    rw [Domain, add, add]
    by_cases h : within (b :: bs) .float = true
    · simp [pick, h, disjoint h, Accept]
    · by_cases t : within (b :: bs) .str = true <;>
        simp [pick, h, t, Accept]

theorem wait_iff (xs : List Base) : pick xs = .wait ↔ xs = [] := by
  cases xs <;> simp [pick] <;> split <;> simp_all <;> split <;> simp

theorem reject_iff (xs : List Base) : pick xs = .reject ↔ ¬ Domain xs := by
  cases xs <;> simp [pick, Domain, within] <;> split <;> simp_all

theorem mixed (xs ys zs : List Base) :
    ¬ Domain (xs ++ [.int] ++ ys ++ [.str] ++ zs) := by
  simp [Domain, within, List.all_append, Base.below]

theorem numbers : pick [.int, .rat, .float] = .use .float := by decide
theorem strings : pick [.str] = .use .str := by decide

abbrev Values := Nat → List Base

def Fits (ids : List Nat) (v : Values) := Domain (ids.flatMap v)

def check (l r saved : List Nat) := BranchInputs.same (l ++ r) saved

theorem within_iff (ids : List Nat) (v : Values) (d : Base) :
    within (ids.flatMap v) d = true ↔ ∀ i ∈ ids, within (v i) d = true := by
  simp only [within, List.all_eq_true, List.mem_flatMap]
  exact ⟨fun h i hi a ha => h a ⟨i, hi, ha⟩, fun h a ⟨i, hi, ha⟩ => h i hi a ha⟩

def witness (i j : Nat) : List Base := if j = i then [.bool] else []

theorem detects (i : Nat) (ids : List Nat) : Fits ids (witness i) ↔ i ∉ ids := by
  simp only [Fits, Domain, within_iff]
  constructor
  · intro h hi
    rcases h with h | h <;> have := h i hi <;> simp [witness, within, Base.below] at this
  · intro h
    exact .inl fun j hj => by
      have ne : j ≠ i := fun eq => h (eq ▸ hj)
      simp [witness, ne, within]

theorem check_iff (l r saved : List Nat) :
    check l r saved = true ↔ ∀ v, Fits (l ++ r) v ↔ Fits saved v := by
  rw [check, BranchInputs.same_iff]
  constructor
  · intro h v
    simp only [Fits, Domain, within_iff, h]
  · intro h i
    have := h (witness i)
    rw [detects, detects] at this
    simpa only [Decidable.not_not] using not_congr this

theorem combine (ids : List Nat) (a b : Values) (d : Base) :
    within (ids.flatMap (fun i => a i ++ b i)) d = true ↔
    within (ids.flatMap a ++ ids.flatMap b) d = true := by
  have add (xs ys : List Base) : within (xs ++ ys) d = true ↔
      within xs d = true ∧ within ys d = true := by simp [within]
  simp only [add, within_iff, forall_and]

theorem staged (l r saved : List Nat) (ok : check l r saved = true) (a b : Values) :
    Accept (pick (saved.flatMap a)) (saved.flatMap b) ↔
      Fits (l ++ r) (fun i => a i ++ b i) := by
  rw [(check_iff _ _ _).mp ok, Fits, residual_iff]
  simp only [Domain, combine]

end Yulang.ComparisonInputs
