import Yulang.DemandDagBudget

/-!
# Structural scope of register references

Projection follows only slots that already occur in the port.
In particular it cannot create a dependency on a later register.
-/

namespace Yulang.Demand.Interface.Dag

open SignedStructural

variable {d n m : Nat} {K ι : Type}
local notation "P" => Port (ι ⊕ Nat) d K
local notation "O" => Output (ι ⊕ Nat) d K
local notation "F" => Footprint (ι ⊕ Nat) d K
local notation "A" => Test (ι ⊕ Nat) d K

def EarlierOut (n : Nat) : O → Prop
  | .known _ | .slot (.inl _) => True
  | .slot (.inr j) => j < n
  | .pair p q | .join p q => EarlierOut n p ∧ EarlierOut n q
  | .tag _ p => EarlierOut n p

def EarlierFx (n : Nat) : F → Prop
  | .known _ | .slot (.inl _) => True
  | .slot (.inr j) => j < n
  | .join p q => EarlierFx n p ∧ EarlierFx n q
  | .wrap _ p | .mask _ p => EarlierFx n p

def Earlier (n : Nat) (p : P) : Prop := EarlierOut n p.out ∧ EarlierFx n p.fx

theorem EarlierOut.weaken {p : O} (h : EarlierOut n p) (le : n ≤ m) : EarlierOut m p := by
  induction p with
  | known => trivial
  | slot i =>
    cases i with
    | inl => trivial
    | inr => exact Nat.lt_of_lt_of_le h le
  | pair p q l r | join p q l r => exact ⟨l h.1, r h.2⟩
  | tag _ p ih => exact ih h

theorem EarlierFx.weaken {p : F} (h : EarlierFx n p) (le : n ≤ m) : EarlierFx m p := by
  induction p with
  | known => trivial
  | slot i =>
    cases i with
    | inl => trivial
    | inr => exact Nat.lt_of_lt_of_le h le
  | join p q l r => exact ⟨l h.1, r h.2⟩
  | wrap _ p ih | mask _ p ih => exact ih h

theorem Earlier.weaken {p : P} (h : Earlier n p) (le : n ≤ m) : Earlier m p :=
  ⟨h.1.weaken le, h.2.weaken le⟩

private def Bounded (n : Nat) (q : Circuit A) := Requires q (fun j _ => j < n)

private theorem bounded_yes : Bounded (ι := ι) (K := K) (d := d) n .yes := by
  intro j x h
  simp at h

private theorem bounded_no : Bounded (ι := ι) (K := K) (d := d) n .no := by
  intro j x h
  simp at h

private theorem Bounded.conj {p q : Circuit A} (l : Bounded n p) (r : Bounded n q) :
    Bounded n (p.conj q) := by
  unfold Circuit.conj
  split
  · exact bounded_no
  · exact bounded_no
  · exact r
  · exact l
  · exact Budget.requires_both.mpr ⟨l, r⟩

private theorem Bounded.disj {p q : Circuit A} (l : Bounded n p) (r : Bounded n q) :
    Bounded n (p.disj q) := by
  unfold Circuit.disj
  split
  · exact bounded_yes
  · exact bounded_yes
  · exact r
  · exact l
  · intro j x mem
    rw [Circuit.atoms_either, List.mem_append] at mem
    exact mem.elim (l j x) (r j x)

variable [DecidableEq K]

theorem EarlierFx.requires {p : F} (h : EarlierFx n p) (r : Directed.Row d K) :
    Requires (p.test r) (fun j _ => j < n) := by
  induction p generalizing r with
  | known s =>
    rw [Footprint.test]
    split
    · exact bounded_yes
    · exact bounded_no
  | slot i =>
    cases i with
    | inl i =>
      intro j x mem
      cases x <;> simp [Footprint.test, Need.atReg] at mem
    | inr i => exact (Budget.requires_reg (i := i) (x := .row r)).mpr h
  | join p q l k => exact Budget.requires_both.mpr ⟨l h.1 r, k h.2 r⟩
  | wrap _ p ih | mask _ p ih => rw [Footprint.test]; exact ih h _

theorem EarlierOut.requires {p : O} (h : EarlierOut n p) (t : Ty d K) :
    Requires (p.test t) (fun j _ => j < n) := by
  change Bounded n (p.test t)
  induction p generalizing t with
  | known s =>
    have check (u : Ty d K) : Bounded (ι := ι) (K := K) (d := d) n
        (if StructuralDecisions.checkSigned s u then .yes else .no) := by
      split
      · exact bounded_yes
      · exact bounded_no
    cases t with
    | top => exact bounded_yes
    | _ => exact check _
  | slot i =>
    have atom (u : Ty d K) : Bounded n (.atom (.value i u)) := by
      cases i with
      | inl i =>
        intro j x mem
        cases x <;> simp [Need.atReg] at mem
      | inr i => exact (Budget.requires_reg (i := i) (x := .value u)).mpr h
    cases t with
    | top => exact bounded_yes
    | _ => exact atom _
  | join p q l r =>
    have prod (u : Ty d K) := (l h.1 u).conj (r h.2 u)
    cases t with
    | top => exact bounded_yes
    | _ => exact prod _
  | pair p q l r =>
    induction t with
    | top => exact bounded_yes
    | union _ _ x y => exact x.disj y
    | inter _ _ x y => exact x.conj y
    | pair a b => exact (l h.1 a).conj (r h.2 b)
    | _ => exact bounded_no
  | tag l p ih =>
    induction t with
    | top => exact bounded_yes
    | union _ _ x y => exact x.disj y
    | inter _ _ x y => exact x.conj y
    | variant j a =>
      change Bounded n (if l = j then p.test a else .no)
      split
      · exact ih h a
      · exact bounded_no
    | _ => exact bounded_no

theorem Earlier.requires {p : P} (h : Earlier n p) (x : Need d K) :
    Requires (x.project p) (fun j _ => j < n) := by
  cases x with
  | value t => exact h.1.requires t
  | row r => exact h.2.requires r

end Yulang.Demand.Interface.Dag
