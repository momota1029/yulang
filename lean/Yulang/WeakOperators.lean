import Yulang.ComparisonInputs

/-!
# One primitive operator for a stored function (§4.7, §6.3)

A weak operator has a single dictionary for all uses. A fresh wrapper
input can remain uninstantiated even after calls have supplied evidence
at its shared receiver. The same upper bound must then apply to every
further contribution from that input.

The theorem starts from the primitive tags reaching the receiver. It
does not recover the graph from source, choose user methods, or compute
the representation of the result of a division.
-/
namespace Yulang.WeakOperators

open Fresh (Base)
open ComparisonInputs (within)

inductive Op where
  | number | add | eq
  deriving DecidableEq

def allowed (op : Op) : Base → Bool
  | .float => true
  | .str => op != .number
  | .bool => op == .eq
  | _ => false

def Fits (op : Op) (xs : List Base) (d : Base) : Prop :=
  allowed op d = true ∧ ∀ x ∈ xs, x.below d = true

def family : Base → Base
  | .str => .str
  | .bool => .bool
  | _ => .float

theorem determined {op : Op} {x d : Base} (a : allowed op d = true)
    (b : x.below d = true) : family x = d := by
  cases x <;> cases d <;> simp_all [allowed, Base.below, family]

/-- Absence of a primitive choice leaves the operator unresolved. -/
def pick (op : Op) : List Base → Option Base
  | [] => none
  | x :: xs =>
    let d := family x
    if allowed op d && within xs d then some d else none

theorem exact (op : Op) (xs : List Base) (d : Base) :
    pick op xs = some d ↔ xs ≠ [] ∧ Fits op xs d := by
  cases xs with
  | nil => simp [pick]
  | cons x xs =>
    constructor
    · intro h
      simp only [pick] at h
      split at h
      · rename_i ok
        obtain ⟨a, rest⟩ := Bool.and_eq_true_iff.mp ok
        cases Option.some.inj h
        have first : x.below (family x) = true := by cases x <;> rfl
        exact ⟨by simp, a, by simpa [first] using (List.all_eq_true.mp rest)⟩
      · contradiction
    · rintro ⟨_, a, b⟩
      have f := determined a (b x (by simp))
      have t : within xs d = true :=
        List.all_eq_true.mpr (fun y hy => b y (by simp [hy]))
      simp [pick, f, a, t]

theorem unique {op : Op} {xs : List Base} {d e : Base} (ne : xs ≠ [])
    (a : Fits op xs d) (b : Fits op xs e) : d = e :=
  Option.some.inj (((exact op xs d).mpr ⟨ne, a⟩).symm.trans
    ((exact op xs e).mpr ⟨ne, b⟩))

theorem pending (op : Op) (xs : List Base) :
    pick op xs = none ↔ xs = [] ∨ ¬ ∃ d, Fits op xs d := by
  constructor
  · intro h
    by_cases empty : xs = []
    · exact .inl empty
    · right
      rintro ⟨d, ok⟩
      rw [(exact op xs d).mpr ⟨empty, ok⟩] at h
      contradiction
  · intro h
    cases he : pick op xs with
    | none => rfl
    | some d =>
      obtain ⟨ne, ok⟩ := (exact op xs d).mp he
      exact (h.elim ne (fun bad => bad ⟨d, ok⟩)).elim

theorem wrapper_iff {op : Op} {xs : List Base} {d : Base}
    (chosen : pick op xs = some d) (ys : List Base) :
    (∃ e, Fits op (xs ++ ys) e) ↔ within ys d = true := by
  obtain ⟨ne, a, b⟩ := (exact op xs d).mp chosen
  constructor
  · rintro ⟨e, c, h⟩
    have same := unique (op := op) (d := d) (e := e) ne ⟨a, b⟩
      ⟨c, fun x hx => h x (List.mem_append_left _ hx)⟩
    rw [same]
    exact List.all_eq_true.mpr (fun x hx => h x (List.mem_append_right _ hx))
  · intro h
    exact ⟨d, a, fun x hx =>
      (List.mem_append.mp hx).elim (b x) (List.all_eq_true.mp h x)⟩

theorem aliases (op : Op) {xs ys : List Base} (same : ∀ b, b ∈ xs ↔ b ∈ ys) :
    pick op xs = pick op ys := by
  have iff (d : Base) : pick op xs = some d ↔ pick op ys = some d := by
    rw [exact, exact]
    have nonempty (zs : List Base) : zs ≠ [] ↔ ∃ b, b ∈ zs := by
      cases zs <;> simp
    have ne : xs ≠ [] ↔ ys ≠ [] := by
      rw [nonempty, nonempty]
      simp only [same]
    simp only [Fits, ne, same]
  cases hx : pick op xs with
  | some d => exact ((iff d).mp hx).symm
  | none =>
    cases hy : pick op ys with
    | none => rfl
    | some d =>
      rw [(iff d).mpr hy] at hx
      contradiction

def check (op : Op) (xs : List Base) (answer : Option Base) :=
  decide (pick op xs = answer)

theorem checked (op : Op) (xs : List Base) (d : Base) :
    check op xs (some d) = true ↔ xs ≠ [] ∧ Fits op xs d := by
  simpa [check] using exact op xs d

theorem unresolved (op : Op) (xs : List Base) :
    check op xs none = true ↔ xs = [] ∨ ¬ ∃ d, Fits op xs d := by
  simpa [check] using pending op xs

end Yulang.WeakOperators
