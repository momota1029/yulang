import Fresh.ScriptRowSpreads

/-! §3.1 and §4.3. Direct items of one record expression. The RHS of
    each item already has its own layout and immediate row port. -/
namespace Fresh.Effect.ScriptRows.Records
open Products Spreads
variable {κ : Type} {n : Nat}

inductive Item (κ : Type) where
  | named (key : κ) (port now : Nat)
  | spread (fields : Products.Layout κ) (now : Nat)

def Item.fields : Item κ → Products.Layout κ
  | .named k i _ => [(k,i)]
  | .spread fs _ => fs

def Item.action : Item κ → Nat
  | .named _ _ i | .spread _ i => i

def count : List (Item κ) → Nat
  | [] => 0
  | .named .. :: xs => count xs
  | .spread .. :: xs => count xs + 1

/-- One flag per direct item, continuing past an error. Each brace
    starts at false, independently of the contents of its RHSs. -/
def flags (seen : Bool) : List (Item κ) → List Bool
  | [] => []
  | .named .. :: xs => false :: flags seen xs
  | .spread .. :: xs => seen :: flags true xs

theorem marker (prior rest : List (Item κ)) (fs : Products.Layout κ) (i : Nat) (seen : Bool) :
    (flags seen (prior ++ .spread fs i :: rest)).drop prior.length =
      (seen || decide (0 < count prior)) :: flags true rest := by
  induction prior generalizing seen with
  | nil => simp [flags, count]
  | cons x xs ih =>
    cases x <;> simp [flags, count, ih] <;> rfl

theorem clean (xs : List (Item κ)) (seen : Bool) :
    true ∉ flags seen xs ↔ count xs + seen.toNat ≤ 1 := by
  induction xs generalizing seen with
  | nil => cases seen <;> simp [flags, count]
  | cons x xs ih =>
    cases x <;> cases seen <;> simp [flags, count, ih] <;> omega

variable [DecidableEq κ]

/-- Offer each item only the keys still required after earlier items. -/
def route : List (Item κ) → Products.Layout κ → Graph → Graph
  | [], _, g => g
  | x :: xs, need, g =>
    route xs (Spreads.remaining x.fields need) (connect x.fields need g)

theorem routed (xs : List (Item κ)) (need : Products.Layout κ) (g : Graph)
    (ρ : Atom → Row n) (r : Nat → Row n) :
    (route xs need g).Model ρ r ↔ g.Model ρ r ∧ Respects (xs.flatMap Item.fields) need r := by
  induction xs generalizing g need with
  | nil =>
    simp [route, Respects, field]
  | cons x xs ih =>
    rw [route, ih, models, List.flatMap_cons, Spreads.split, and_assoc]

def compile (xs : List (Item κ)) (need : Products.Layout κ) (g : Graph) (now : Nat) : Option Graph :=
  if true ∈ flags false xs then none
  else if Products.accepts (xs.flatMap Item.fields) need then
    some (route xs need (strict g (xs.map Item.action) now))
  else none

theorem accepted (xs : List (Item κ)) (need : Products.Layout κ) (g : Graph) (now : Nat) :
    (compile xs need g now).isSome = true ↔ count xs ≤ 1 ∧
      ∀ k j, (k,j) ∈ need → ∃ p, field k (xs.flatMap Item.fields) = some p := by
  rw [← width]
  by_cases h : true ∈ flags false xs
  · have bad : ¬count xs ≤ 1 := fun ok => (clean xs false).mpr (by simpa using ok) h
    simp [compile, h, bad]
  · have ok : count xs ≤ 1 := by simpa using (clean xs false).mp h
    simp [compile, h, ok]

theorem exact (xs : List (Item κ)) (need : Products.Layout κ) (g : Graph) (now : Nat)
    (input shared : Nat → Row n) (i : Nat) (m : Mark n) :
    (∃ h, compile xs need g now = some h ∧ h.result (Atom.eval input shared) i m) ↔
    (count xs ≤ 1 ∧ (∀ k j, (k,j) ∈ need → ∃ p, field k (xs.flatMap Item.fields) = some p)) ∧
      ∀ r, g.Model (Atom.eval input shared) r →
        (∀ j ∈ xs.map Item.action, ∀ x, r j x → r now x) →
        Respects (xs.flatMap Item.fields) need r → r i m := by
  rw [← accepted xs need g now]
  unfold compile
  split
  · simp
  split
  · simp only [Option.some.injEq, exists_eq_left', Option.isSome_some, true_and]
    rw [Graph.exact]
    simp only [routed, strict_model, and_imp]
  · simp

end Fresh.Effect.ScriptRows.Records
