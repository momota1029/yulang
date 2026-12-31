import Yulang.DemandSearch

/-!
# Open demands

A trace lists requirements on free de Bruijn indices for *one* correlated
choice of witnesses. Conjunction appends traces. At a binder we transfer
the whole local list to the supplier and shift only the escaping indices.
The supplier itself can have free indices.
-/

namespace Yulang.Demand

variable {C : Type}

abbrev Trace (C : Type) := List (Nat × C)
abbrev Env (C : Type) := Nat → C → Prop
abbrev Query (C : Type) := Search (C ⊕ Bool) (Trace C)

def Covers (E : Env C) (t : Trace C) : Prop := ∀ p ∈ t, E p.1 p.2

def Sat (E : Env C) (q : Query C) : Prop := q.accept (Covers E)

def test (b : Bool) : Query C := if b then .ok [] else .fail

def ask (n : Nat) (c : C) : Query C := .ok [(n, c)]

def both (p q : Query C) : Query C :=
  p.bind fun t => q.bind fun u => .ok (t ++ u)

def pick (f : C → Query C) : Query C :=
  .step fun i => match i with | .inl a => f a | .inr _ => .fail

def alt (p q : Unit → Query C) : Query C :=
  .step fun i => match i with
    | .inl _ => .fail
    | .inr true => p ()
    | .inr false => q ()

def batch (p : C → Query C) : List C → Query C
  | [] => .ok []
  | x :: xs => both (p x) (batch p xs)

def plans (p : C → Query C) : List (List C) → Query C
  | [] => .fail
  | [xs] => batch p xs
  | xs :: ys :: rest => alt (fun _ => batch p xs) (fun _ => plans p (ys :: rest))

variable {E : Env C}

@[simp] theorem sat_test (b : Bool) : Sat E (test b) ↔ b = true := by
  cases b <;> simp [Sat, test, Search.accept, Covers]

@[simp] theorem sat_ask (n : Nat) (c : C) : Sat E (ask n c) ↔ E n c := by
  simp [Sat, ask, Search.accept, Covers]

@[simp] theorem sat_pick (f : C → Query C) : Sat E (pick f) ↔ ∃ c, Sat E (f c) := by
  simp [Sat, pick, Search.accept, Sum.exists]

@[simp] theorem sat_alt (p q : Unit → Query C) :
    Sat E (alt p q) ↔ Sat E (p ()) ∨ Sat E (q ()) := by
  simp [Sat, alt, Search.accept, Sum.exists, Bool.exists_bool, or_comm]

@[simp] theorem sat_both (p q : Query C) : Sat E (both p q) ↔ Sat E p ∧ Sat E q := by
  unfold Sat both
  simp only [Search.accept_bind, Search.accept]
  rw [p.accept_iff, p.accept_iff (Covers E)]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨u, hu, htu⟩ := (q.accept_iff _).mp h
    obtain ⟨ct, cu⟩ := List.forall_mem_append.mp htu
    exact ⟨⟨t, ht, ct⟩, (q.accept_iff _).mpr ⟨u, hu, cu⟩⟩
  · rintro ⟨⟨t, ht, ct⟩, h⟩
    obtain ⟨u, hu, cu⟩ := (q.accept_iff _).mp h
    exact ⟨t, ht, (q.accept_iff _).mpr ⟨u, hu, List.forall_mem_append.mpr ⟨ct, cu⟩⟩⟩

@[simp] theorem sat_batch (p : C → Query C) (xs : List C) :
    Sat E (batch p xs) ↔ ∀ x ∈ xs, Sat E (p x) := by
  induction xs with
  | nil => simp [batch, Sat, Search.accept, Covers]
  | cons x xs ih => simp [batch, ih]

@[simp] theorem sat_plans (p : C → Query C) (xss : List (List C)) :
    Sat E (plans p xss) ↔ ∃ xs ∈ xss, ∀ x ∈ xs, Sat E (p x) := by
  induction xss with
  | nil => simp [plans, Sat, Search.accept]
  | cons xs xss ih =>
    cases xss with
    | nil => simp [plans]
    | cons ys rest =>
      rw [plans, sat_alt, sat_batch, ih]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

def localDemands : Trace C → List C
  | [] => []
  | (0, c) :: rest => c :: localDemands rest
  | (_ + 1, _) :: rest => localDemands rest

def outer : Trace C → Trace C
  | [] => []
  | (0, _) :: rest => outer rest
  | (n + 1, c) :: rest => (n, c) :: outer rest

def push (R : C → Prop) (E : Env C) : Env C
  | 0 => R
  | n + 1 => E n

theorem covers_push (R : C → Prop) (t : Trace C) :
    Covers (push R E) t ↔ Covers E (outer t) ∧ ∀ c ∈ localDemands t, R c := by
  induction t with
  | nil => simp [Covers, outer, localDemands]
  | cons x xs ih =>
    rcases x with ⟨_ | n, c⟩ <;>
      simp only [Covers, List.forall_mem_cons, outer, push, localDemands] at * <;> grind

def plug (body : Query C) (k : List C → Query C) : Query C :=
  body.bind fun t => both (.ok (outer t)) (k (localDemands t))

theorem sat_plug (body : Query C) (k : List C → Query C) :
    Sat E (plug body k) ↔ ∃ t, body.accept (· = t) ∧ Covers E (outer t) ∧
        Sat E (k (localDemands t)) := by
  unfold plug Sat
  rw [Search.accept_bind, body.accept_iff]
  exact exists_congr fun t => and_congr_right fun _ => sat_both _ _ (E := E)

theorem sat_push (R : C → Prop) (body : Query C) :
    Sat (push R E) body ↔ ∃ t, body.accept (· = t) ∧ Covers E (outer t) ∧
        ∀ c ∈ localDemands t, R c := by
  unfold Sat
  rw [body.accept_iff]
  simp only [covers_push]

/-- The strongest comparison observable through *all* upward suppliers.
The matching trace on the right may depend on the entire left trace. -/
theorem entails_iff (le : C → C → Prop) (refl : ∀ x, le x x)
    (trans : ∀ {a b c}, le a b → le b c → le a c) (p q : Query C) :
    (∀ E : Env C, (∀ n a b, E n a → le a b → E n b) → Sat E p → Sat E q) ↔
      ∀ t, p.accept (· = t) → ∃ u, q.accept (· = u) ∧
        ∀ z ∈ u, ∃ a, (z.1, a) ∈ t ∧ le a z.2 := by
  constructor
  · intro h t ht
    let E : Env C := fun n b => ∃ a, (n, a) ∈ t ∧ le a b
    have up : ∀ n a b, E n a → le a b → E n b := by
      rintro n a b ⟨x, hx, ha⟩ hab
      exact ⟨x, hx, trans ha hab⟩
    have hp : Sat E p := (p.accept_iff _).mpr ⟨t, ht, fun z hz => ⟨z.2, hz, refl _⟩⟩
    exact (q.accept_iff _).mp (h E up hp)
  · intro h E up hp
    obtain ⟨t, ht, ct⟩ := (p.accept_iff _).mp hp
    obtain ⟨u, hu, cu⟩ := h t ht
    refine (q.accept_iff _).mpr ⟨u, hu, ?_⟩
    intro z hz
    obtain ⟨a, ha, le⟩ := cu z hz
    exact up z.1 a z.2 (ct (z.1, a) ha) le

end Yulang.Demand
