import Yulang.DemandDagEarlier

/-! Scope bounds for every test emitted by a port. -/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n m k : Nat} {K Op ι : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "A" => Test (ι ⊕ Nat) d K
local notation "P" => Port (ι ⊕ Nat) d K

def Usable (n : Nat) : A → Prop
  | .lo (.inr _) _ => False
  | .value (.inr i) _ | .row (.inr i) _ => i < n
  | _ => True

def Ready (n : Nat) : Circuit A → Prop
  | .yes | .no => True
  | .atom a => Usable n a
  | .both p q | .either p q => Ready n p ∧ Ready n q

theorem Ready.weaken {q : Circuit A} (h : Ready n q) (le : n ≤ m) : Ready m q := by
  induction q with
  | yes | no => trivial
  | both _ _ l r | either _ _ l r => exact ⟨l h.1, r h.2⟩
  | atom a =>
    cases a with
    | lo i _ => cases i <;> exact h
    | value i _ | row i _ =>
      cases i with
      | inl => trivial
      | inr => exact Nat.lt_of_lt_of_le h le

theorem Ready.conj {p q : Circuit A} (l : Ready n p) (r : Ready n q) :
    Ready n (p.conj q) := by
  unfold Circuit.conj
  split
  · trivial
  · trivial
  · exact r
  · exact l
  · exact ⟨l, r⟩

private theorem Ready.disj {p q : Circuit A} (l : Ready n p) (r : Ready n q) :
    Ready n (p.disj q) := by
  unfold Circuit.disj
  split
  · trivial
  · trivial
  · exact r
  · exact l
  · exact ⟨l, r⟩

theorem Ready.subst {α : Type} {f : α → Circuit A} (q : Circuit α)
    (h : ∀ a, Ready n (f a)) : Ready n (q.subst f) := by
  induction q with
  | yes | no => trivial
  | atom a => exact h a
  | both _ _ l r | either _ _ l r => exact ⟨l, r⟩

variable [DecidableEq K]

theorem EarlierFx.ready {f : Footprint (ι ⊕ Nat) d K} (h : EarlierFx n f)
    (r : Directed.Row d K) : Ready n (f.test r) := by
  induction f generalizing r with
  | known =>
    rw [Footprint.test]
    split <;> trivial
  | slot i => cases i <;> exact h
  | join _ _ l k => exact ⟨l h.1 r, k h.2 r⟩
  | wrap _ _ ih | mask _ _ ih => rw [Footprint.test]; exact ih h _

theorem EarlierOut.ready {o : Output (ι ⊕ Nat) d K} (h : EarlierOut n o)
    (t : Ty d K) : Ready n (o.test t) := by
  induction o generalizing t with
  | known s =>
    have check (u : Ty d K) : Ready (ι := ι) (K := K) (d := d) n
        (if StructuralDecisions.checkSigned s u then .yes else .no) := by
      split <;> trivial
    cases t with
    | top => trivial
    | _ => exact check _
  | slot i =>
    have atom (u : Ty d K) : Ready n (.atom (.value i u)) := by
      cases i <;> exact h
    cases t with
    | top => trivial
    | _ => exact atom _
  | join p q l r =>
    have prod (u : Ty d K) := (l h.1 u).conj (r h.2 u)
    cases t with
    | top => trivial
    | _ => exact prod _
  | pair p q l r =>
    induction t with
    | union _ _ x y => exact x.disj y
    | inter _ _ x y => exact x.conj y
    | pair a b => exact (l h.1 a).conj (r h.2 b)
    | _ => trivial
  | tag l p ih =>
    induction t with
    | union _ _ x y => exact x.disj y
    | inter _ _ x y => exact x.conj y
    | variant j a =>
      change Ready n (if l = j then p.test a else .no)
      split
      · exact ih h a
      · trivial
    | _ => trivial

theorem Earlier.ready {p : P} (h : Earlier n p) (x : Need d K) :
    Ready n (x.project p) := by
  cases x with
  | value t => exact h.1.ready t
  | row r => exact h.2.ready r

theorem Earlier.test_ready {p : P} (h : Earlier n p) (c : C) :
    Ready n (p.test c) :=
  (h.1.ready c.1).conj (h.2.ready c.2)

end Yulang.Demand.Interface.Dag
