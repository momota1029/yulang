import Yulang.StructuralBatch

/-!
# Bounded eligibility check for simultaneous comparison

Spend one unit before inspecting a node. A failed left child stops the
check, and a successful one passes its remaining budget to the right.
Both arrow rows are inspected only for emptiness.
-/
namespace Yulang.StructuralDecisions.Batch

open SignedStructural
variable {d : Nat} {K : Type u}
local notation "T" => Ty d K

def RowFree : T → Prop
  | .bottom | .top | .base _ => True
  | .pair x y | .union x y | .inter x y => RowFree x ∧ RowFree y
  | .variant _ x => RowFree x
  | .arrow x u y v => u = [] ∧ v = [] ∧ RowFree x ∧ RowFree y
  | .emptyRecord | .record .. => False

inductive Limit where
  | fits (rest : Nat)
  | unsupported
  | exhausted
  deriving DecidableEq

@[inline] private def Limit.bind (l : Limit) (f : Nat → Limit) : Limit :=
  match l with
  | .fits n => f n
  | .unsupported => .unsupported
  | .exhausted => .exhausted

private theorem Limit.bind_fits (l : Limit) (f : Nat → Limit) (r : Nat) :
    l.bind f = .fits r ↔ ∃ n, l = .fits n ∧ f n = .fits r := by
  cases l <;> simp [Limit.bind]

def limit (t : T) (budget : Nat) : Limit :=
  match budget with
  | 0 => .exhausted
  | k + 1 =>
    match t with
    | .bottom | .top | .base _ => .fits k
    | .variant _ x => limit x k
    | .pair x y | .union x y | .inter x y => (limit x k).bind (limit y)
    | .arrow x u y v =>
      if u.isEmpty && v.isEmpty then (limit x k).bind (limit y) else .unsupported
    | .emptyRecord | .record .. => .unsupported
termination_by structural t

private theorem split_budget (P Q : Prop) (k a b r : Nat) :
    (∃ n, (P ∧ k = a + n) ∧ Q ∧ n = b + r) ↔ (P ∧ Q) ∧ k + 1 = 1 + a + b + r := by
  constructor
  · rintro ⟨_, ⟨p, h⟩, q, e⟩
    exact ⟨⟨p, q⟩, by omega⟩
  · rintro ⟨⟨p, q⟩, h⟩
    exact ⟨b + r, ⟨p, by omega⟩, q, rfl⟩

theorem limit_fit (t : T) (budget r : Nat) :
    limit t budget = .fits r ↔ RowFree t ∧ budget = nodes t + r := by
  induction t generalizing budget r with
  | pair x y l h | union x y l h | inter x y l h =>
    cases budget with
    | zero => simp [limit, nodes]; omega
    | succ k =>
      simp only [limit, Limit.bind_fits, l, h, RowFree, nodes]
      exact split_budget ..
  | arrow x u y v l h =>
    cases budget with
    | zero => simp [limit, nodes]; omega
    | succ k =>
      rw [limit]
      split
      · rename_i empty
        simp only [Bool.and_eq_true, List.isEmpty_iff] at empty
        simp only [Limit.bind_fits, l, h, RowFree, nodes, empty.1, empty.2, true_and]
        exact split_budget ..
      · rename_i nonempty
        simp only [Bool.and_eq_true, List.isEmpty_iff] at nonempty
        simp [RowFree]
        intro hu hv
        exact False.elim (nonempty ⟨hu, hv⟩)
  | variant i x ih =>
    cases budget <;> simp [limit, nodes, RowFree, ih] <;> omega
  | _ => cases budget <;> simp [limit, nodes, RowFree] <;> omega

private theorem exhausted_children (x y : T) (k : Nat)
    (l : ∀ b, limit x b = .exhausted → b < nodes x)
    (r : ∀ b, limit y b = .exhausted → b < nodes y)
    (h : (limit x k).bind (limit y) = .exhausted) :
    k + 1 < 1 + nodes x + nodes y := by
  cases e : limit x k with
  | fits m =>
    rw [e, Limit.bind] at h
    have := ((limit_fit x k m).mp e).2
    have := r m h
    omega
  | exhausted => have := l k e; omega
  | unsupported => rw [e, Limit.bind] at h; contradiction

theorem limit_exhausted (t : T) (budget : Nat) (h : limit t budget = .exhausted) :
    budget < nodes t := by
  induction t generalizing budget with
  | pair x y l r | union x y l r | inter x y l r =>
    cases budget with
    | zero => simp only [nodes]; omega
    | succ k => exact exhausted_children x y k l r h
  | arrow x u y v l r =>
    cases budget with
    | zero => simp only [nodes]; omega
    | succ k =>
      rw [limit] at h
      split at h
      · exact exhausted_children x y k l r h
      · contradiction
  | variant i x ih =>
    cases budget with
    | zero => simp only [nodes]; omega
    | succ k => have := ih k h; simp only [nodes]; omega
  | _ => cases budget <;> simp [limit] at h <;> simp only [nodes] <;> omega

def fit (t : T) (budget : Nat) : Option Nat :=
  match limit t budget with
  | .fits r => some r
  | .unsupported | .exhausted => none

theorem fit_iff (t : T) (budget r : Nat) :
    fit t budget = some r ↔ RowFree t ∧ budget = nodes t + r := by
  rw [← limit_fit t budget r]
  unfold fit
  cases limit t budget <;> simp

end Yulang.StructuralDecisions.Batch
