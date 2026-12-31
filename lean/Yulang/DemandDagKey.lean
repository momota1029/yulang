import Yulang.DemandBuildForm

/-!
# Fixed-depth keys for sharing interface ports

A key records only root constructors, a possible tag label, and slot
identifiers. Unsupported outputs, nonempty concrete rows, masking and
boundaries yield no key. Neither type structure nor effect keys have to
support comparison.
-/

namespace Yulang.Demand.Interface.Dag

abbrev Key (α : Type) := (Nat × α × α) × Option (Bool × α × α)

variable {α K : Type} {d : Nat}

section Order

attribute [local instance] lexOrd

scoped instance [Ord α] : Ord (Key α) := inferInstanceAs
  (Ord ((Nat × α × α) × Option (Bool × α × α)))

end Order

/-- Codes 0, 1, and 2 distinguish a slot, a pair, and a join. Codes
starting at 3 store a variant label. Unary shapes repeat the slot. -/
private def outputKey : Output α d K → Option (Nat × α × α)
  | .slot i => some (0, i, i)
  | .pair (.slot i) (.slot j) => some (1, i, j)
  | .join (.slot i) (.slot j) => some (2, i, j)
  | .tag l (.slot i) => some (l + 3, i, i)
  | _ => none

/-- The inner none is the empty row. The outer none declines to share. -/
private def rowKey : Footprint α d K → Option (Option (Bool × α × α))
  | .known [] => some none
  | .slot i => some (some (false, i, i))
  | .join (.slot i) (.slot j) => some (some (true, i, j))
  | _ => none

def key (p : Port α d K) : Option (Key α) := do
  let out ← outputKey p.out
  let fx ← rowKey p.fx
  return (out, fx)

private def outputOf : Nat × α × α → Output α d K
  | (0, i, _) => .slot i
  | (1, i, j) => .pair (.slot i) (.slot j)
  | (2, i, j) => .join (.slot i) (.slot j)
  | (l + 3, i, _) => .tag l (.slot i)

private def rowOf : Option (Bool × α × α) → Footprint α d K
  | none => .known []
  | some (false, i, _) => .slot i
  | some (true, i, j) => .join (.slot i) (.slot j)

private theorem decode {p : Port α d K} {k : Key α} (h : key p = some k) :
    (⟨outputOf k.1, rowOf k.2⟩ : Port α d K) = p := by
  obtain ⟨out, fx⟩ := p
  simp only [key, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨v, hv, r, hr, rfl⟩ := h
  have vo : outputOf v = out := by
    unfold outputKey at hv
    split at hv <;> cases hv <;> rfl
  have ro : rowOf r = fx := by
    unfold rowKey at hr
    split at hr <;> cases hr <;> rfl
  rw [← vo, ← ro]

theorem key_inj {p q : Port α d K} {k : Key α}
    (hp : key p = some k) (hq : key q = some k) : p = q :=
  (decode hp).symm.trans (decode hq)

theorem key_eq_of_compare [Ord α] [Std.LawfulEqOrd α] {p q : Port α d K} {i j : Key α}
    (hp : key p = some i) (hq : key q = some j) (eq : compare i j = .eq) : p = q := by
  obtain rfl := Std.compare_eq_iff_eq.mp eq
  exact key_inj hp hq

end Yulang.Demand.Interface.Dag
