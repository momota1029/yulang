import Yulang.DemandResult

/-!
# Keeping independent residual constraints separate

Conjunction is a node of its own. It does not copy its right child into
every continuation of the left. A finite disjunction is distinguished
from an unrestricted existential over computations. Only a consumer of
a whole trace, such as a let without a known bound, needs a path through
the conjunction. Erasure into the query calculus specifies the meaning.
-/

namespace Yulang.Demand

inductive Plan (C : Type) where
  | no
  | done (t : Trace C)
  | joint (p q : Plan C)
  | fork (next : Bool → Plan C)
  | need (next : C → Plan C)

namespace Plan

variable {C : Type}

def erase : Plan C → Query C
  | .no => .fail
  | .done t => .ok t
  | .joint p q => both p.erase q.erase
  | .fork f => alt (fun _ => (f true).erase) (fun _ => (f false).erase)
  | .need f => pick fun c => (f c).erase

def Holds (E : Env C) (p : Plan C) := Sat E p.erase

variable {E : Env C}

@[simp] theorem no_iff : Holds E .no ↔ False := Iff.rfl

@[simp] theorem done_iff (t : Trace C) : Holds E (.done t) ↔ Covers E t := Iff.rfl

@[simp] theorem joint_iff (p q : Plan C) :
    Holds E (.joint p q) ↔ Holds E p ∧ Holds E q := sat_both ..

@[simp] theorem fork_iff (f : Bool → Plan C) :
    Holds E (.fork f) ↔ Holds E (f true) ∨ Holds E (f false) :=
  sat_alt (fun _ => (f true).erase) (fun _ => (f false).erase)

@[simp] theorem need_iff (f : C → Plan C) :
    Holds E (.need f) ↔ ∃ a, Holds E (f a) := sat_pick (fun c => (f c).erase)

def guard (b : Bool) : Plan C := if b then .done [] else .no

@[simp] theorem guard_iff (b : Bool) : Holds E (guard b) ↔ b = true := by
  cases b <;> simp [guard, Covers]

def require (n : Nat) (a : C) : Plan C := .done [(n, a)]

@[simp] theorem require_iff (n : Nat) (a : C) : Holds E (require n a) ↔ E n a := by
  simp [require, Covers]

def someOf {α : Type} (f : α → Plan C) : List α → Plan C
  | [] => .no
  | [x] => f x
  | x :: y :: ys => .fork fun b => if b then f x else someOf f (y :: ys)

@[simp] theorem someOf_iff {α : Type} (f : α → Plan C) (xs : List α) :
    Holds E (someOf f xs) ↔ ∃ x ∈ xs, Holds E (f x) := by
  induction xs with
  | nil => simp [someOf]
  | cons x xs ih =>
    cases xs with
    | nil => simp [someOf]
    | cons y ys =>
      rw [someOf, fork_iff]
      simp only [ite_true, Bool.false_eq_true, ite_false, ih, List.mem_cons,
        or_and_right, exists_or, exists_eq_left]

def every (f : C → Plan C) : List C → Plan C
  | [] => .done []
  | x :: xs => .joint (f x) (every f xs)

@[simp] theorem every_iff (f : C → Plan C) (xs : List C) :
    Holds E (every f xs) ↔ ∀ x ∈ xs, Holds E (f x) := by
  induction xs <;> simp_all [every, Covers]

/-- Enumerate correlated paths only when their demands must be observed together. -/
def cut : Plan C → (Trace C → Plan C) → Plan C
  | .no, _ => .no
  | .done t, k => k t
  | .joint p q, k => p.cut fun t => q.cut fun u => k (t ++ u)
  | .fork f, k => .fork fun b => (f b).cut k
  | .need f, k => .need fun c => (f c).cut k

theorem cut_iff (p : Plan C) (k : Trace C → Plan C) :
    Holds E (p.cut k) ↔ p.erase.accept fun t => Holds E (k t) := by
  induction p generalizing k with
  | no | done => rfl
  | joint p q ip iq =>
    simp only [cut, ip, iq, erase, both, Search.accept_bind, Search.accept]
  | fork f ih =>
    simp [cut, ih, erase, alt, Search.accept, Sum.exists, Bool.exists_bool, or_comm]
  | need f ih =>
    simp [cut, ih, erase, pick, Search.accept, Sum.exists]

def bindUses (p : Plan C) (k : List C → Plan C) : Plan C :=
  p.cut fun t => .joint (.done (outer t)) (k (localDemands t))

theorem bindUses_iff (p : Plan C) (k : List C → Plan C) :
    Holds E (p.bindUses k) ↔ Sat E (plug p.erase fun ds => (k ds).erase) := by
  rw [bindUses, cut_iff, p.erase.accept_iff, sat_plug]
  exact exists_congr fun _ => and_congr_right fun _ => joint_iff _ _ (E := E)

/-- Close a known binding at individual leaves. Even under nested binders
there is no need to multiply independent alternatives. -/
def restrict (ok : C → Bool) : Plan C → Plan C
  | .no => .no
  | .done t => if (localDemands t).all ok then .done (outer t) else .no
  | .joint p q => .joint (p.restrict ok) (q.restrict ok)
  | .fork f => .fork fun b => (f b).restrict ok
  | .need f => .need fun a => (f a).restrict ok

theorem restrict_iff (ok : C → Bool) (R : C → Prop) (spec : ∀ c, ok c = true ↔ R c)
    (p : Plan C) : Holds E (p.restrict ok) ↔ Holds (push R E) p := by
  induction p with
  | done t =>
    rw [restrict, done_iff, covers_push]
    split <;> rename_i h <;> simp [List.all_eq_true, spec] at h ⊢ <;> grind
  | _ => simp_all only [restrict, no_iff, joint_iff, fork_iff, need_iff]

end Plan
end Yulang.Demand
