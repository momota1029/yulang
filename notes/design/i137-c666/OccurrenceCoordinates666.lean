import Std

namespace Dots.I137.C666.Coordinate

def u32Modulus : Nat := 4294967296

/-- Source model of two different operations. This does not construct
any CST or claim any actual tree can reach the out-of-range inputs. -/
def castAncestor (n : Nat) : Nat := n % u32Modulus

def checkedChild (n : Nat) : Option Nat :=
  if n < u32Modulus then some n else none

def reserveOrdinal (current : Nat) : Option Nat :=
  if current+1 < u32Modulus then some (current+1) else none

def InBounds (p : List Nat) : Prop :=
  ∀ i ∈ p, i < u32Modulus

theorem cast_ancestor_exact (i : Nat) (h : i < u32Modulus) : castAncestor i = i :=
  Nat.mod_eq_of_lt h

theorem checked_child_exact (i j : Nat) :
    checkedChild i = some j ↔ j = i ∧ i < u32Modulus := by
  by_cases h : i < u32Modulus <;> simp [checkedChild,h,eq_comm]

theorem ancestor_path_exact (p : List Nat) (h : InBounds p) :
    p.map castAncestor = p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    have hi : i < u32Modulus := h i (by simp)
    have hp : InBounds p := fun j m => h j (by simp [m])
    simp [cast_ancestor_exact i hi, ih hp]

theorem ancestor_path_injective_in_bounds (p q : List Nat) (hp : InBounds p) (hq : InBounds q) :
    p.map castAncestor = q.map castAncestor ↔ p = q := by
  rw [ancestor_path_exact p hp,ancestor_path_exact q hq]

def observationPath (p : List Nat) (child : Nat) : Option (List Nat) :=
  (checkedChild child).map (fun i => p.map castAncestor ++ [i])

theorem checked_path_exact (p : List Nat) (hp : InBounds p) (child : Nat) (path : List Nat) :
    observationPath p child = some path ↔ child < u32Modulus ∧ path = p ++ [child] := by
  by_cases h : child < u32Modulus
  · simp [observationPath,checkedChild,h,ancestor_path_exact p hp,eq_comm]
  · simp [observationPath,checkedChild,h]

theorem checked_path_determines_parent_and_child (p q : List Nat) (hp : InBounds p) (hq : InBounds q)
    (child other : Nat) (path : List Nat)
    (a : observationPath p child = some path) (b : observationPath q other = some path) :
    p = q ∧ child = other := by
  have ep := (checked_path_exact p hp child path).mp a
  have eq := (checked_path_exact q hq other path).mp b
  have ends : p ++ [child] = q ++ [other] := ep.2.symm.trans eq.2
  have rev := congrArg List.reverse ends
  simpa [and_comm] using rev

structure Out where
  reportOrdinal : Nat
  nextOrdinal : Nat
  path : List Nat
  deriving DecidableEq, Repr

def emitCoordinate (counter : Nat) (parent : List Nat) (child : Nat) : Option Out := do
  let next ← reserveOrdinal counter
  let path ← observationPath parent child
  return ⟨counter,next,path⟩

theorem emit_iff_budget_and_child (counter : Nat) (parent : List Nat) (hp : InBounds parent)
    (child : Nat) (out : Out) :
    emitCoordinate counter parent child = some out ↔
      counter+1 < u32Modulus ∧ child < u32Modulus ∧
      out = ⟨counter,counter+1,parent++[child]⟩ := by
  by_cases h : counter+1 < u32Modulus <;> by_cases j : child < u32Modulus <;>
    simp [emitCoordinate,reserveOrdinal,observationPath,checkedChild,h,j,ancestor_path_exact parent hp,eq_comm]

theorem record_ordinal_reservation_independent (counter child : Nat) (parent : List Nat)
    (exhausted : ¬counter+1 < u32Modulus) :
    emitCoordinate counter parent child = none := by
  simp [emitCoordinate,reserveOrdinal,exhausted]

theorem u32_coordinate_overflow_not_same_as_path_cast (i : Nat) :
    castAncestor (u32Modulus+i) = castAncestor i ∧
    checkedChild (u32Modulus+i) = none := by
  constructor
  · simp [castAncestor]
  · have notLt : ¬ (u32Modulus+i) < u32Modulus := by omega
    simp [checkedChild,notLt]

#print axioms cast_ancestor_exact
#print axioms checked_child_exact
#print axioms ancestor_path_exact
#print axioms ancestor_path_injective_in_bounds
#print axioms checked_path_exact
#print axioms checked_path_determines_parent_and_child
#print axioms emit_iff_budget_and_child
#print axioms record_ordinal_reservation_independent
#print axioms u32_coordinate_overflow_not_same_as_path_cast

end Dots.I137.C666.Coordinate
