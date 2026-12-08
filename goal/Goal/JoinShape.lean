import Goal.CastExtension

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinShape

inductive Kind where
  | atom
  | record
  | callable
  deriving DecidableEq

def kind : MonoTy → Option Kind
  | .int | .bool | .unit | .nominal _ => some .atom
  | .record _ => some .record
  | .arrow _ _ => some .callable
  | _ => none

def probedKind : Probe → Option Kind
  | .int | .bool | .unit | .nominal _ => some .atom
  | .records | .field _ _ => some .record
  | .call _ _ => some .callable
  | .trivial => none

def disjoint (source target : MonoTy) : Bool :=
  match kind source, kind target with
  | some a, some b => decide (a≠b)
  | _,_ => false

private theorem sees_kind (t : MonoTy) (g : Kind) (declared : kind t = some g)
    (c : CastTable) (k : Nat) (q : Probe) (seen : q.holdsAt c k t) :
    q=.trivial ∨ probedKind q = some g := by
  cases t <;> simp [kind] at declared
  all_goals cases k <;> cases q <;> simp_all [Probe.holdsAt,Probe.step,probedKind]

/-- Incompatible structural classes have no simultaneous nontrivial
observation at any cast table. Distinct atomic heads are deliberately
not called disjoint: implicit casts can make their observations agree. -/
theorem obs_any (source target : MonoTy) (different : disjoint source target = true)
    (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (Ty.any : MonoTy) ↔ q.holdsAt c k source ∧ q.holdsAt c k target := by
  unfold disjoint at different
  cases l : kind source <;> cases r : kind target <;> simp [l,r] at different
  rename_i a b
  have triv : q.holdsAt c k (Ty.any : MonoTy) ↔ q=.trivial := by
    cases k <;> cases q <;> simp [Probe.holdsAt,Probe.step]
  rw [triv]
  constructor
  · rintro rfl
    exact ⟨CastExtension.triv _ _ _,CastExtension.triv _ _ _⟩
  · rintro ⟨lhs,rhs⟩
    rcases sees_kind source a l c k q lhs with yes | la
    · exact yes
    rcases sees_kind target b r c k q rhs with yes | rb
    · exact yes
    exact False.elim (different (Option.some.inj (la.symm.trans rb)))

def merge (source target : MonoTy) : MonoTy :=
  if disjoint source target then .any else .union source target

theorem merge_obs (source target : MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (merge source target) ↔ q.holdsAt c k source ∧ q.holdsAt c k target := by
  by_cases yes : disjoint source target = true
  · exact (by simpa only [merge,yes,ite_true] using obs_any source target yes c k q)
  · unfold merge
    rw [ite_eq_right yes]
    cases k <;> cases q <;> simp [Probe.holdsAt,Probe.step]

end Yulang.Goal.JoinShape
