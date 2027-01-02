/-! Two local identities for math frame reduction. An action returns its state
    and result, or fails. Guards and the spacing transform are pure. -/
namespace Reduction

variable {S C F : Type}
abbrev Action (S F : Type) := S → Option (S × F)
abbrev Guarded (S F : Type) := Bool × Action S F

def choose (fallback : Action S F) : List (Guarded S F) → Action S F
  | [] => fallback
  | (test, body) :: rest => if test then body else choose fallback rest

-- Before, finishing a child was part of the last alternative.
def original (finish : Action S C) (place : C → Action S F)
    (arms : List (Guarded S F)) : Action S F :=
  choose (fun s => do
    let (t, c) ← finish s
    place c t) arms

-- Now we test the same guards before finishing. A selected special arm
-- never sees the placeholder, even if its own action fails.
def prepared (finish : Action S C) (place : C → Action S F) (empty : C)
    (arms : List (Guarded S F)) (s : S) : Option (S × F) := do
  let (t, c) ← if arms.any Prod.fst then some (s, empty) else finish s
  choose (place c) arms t

theorem shortCircuit (finish : Action S C) (place : C → Action S F) (empty : C)
    (arms : List (Guarded S F)) (s : S) :
    prepared finish place empty arms s = original finish place arms s := by
  induction arms with
  | nil => rfl
  | cons arm rest ih =>
    obtain ⟨b, body⟩ := arm
    cases b
    · exact ih
    · rfl

-- The payload includes every field other than the outgoing atom. For a row
-- the payload of the second case uses the original class for the incoming gap.
variable {P A : Type}
def push (row first second third : Bool) (atom prev : A)
    (one : P) (beside : A → P) (two three : P) : Option (P × A) :=
  if first then some (one, atom)
  else if row then some (beside atom, atom)
  else if second then some (two, prev)
  else if third then some (three, prev)
  else none

theorem outgoing (row first second third : Bool) (atom prev : A)
    (one : P) (beside : A → P) (two three : P) (space : A → A) :
    (push row first second third atom prev one beside two three).map
      (fun (p, a) => (p, if row then space a else a)) =
    (let right := if row then space atom else atom
     if first then some (one, right)
     else if row then some (beside atom, right)
     else if second then some (two, prev)
     else if third then some (three, prev)
     else none) := by
  cases row <;> cases first <;> cases second <;> cases third <;> rfl

#print axioms shortCircuit
#print axioms outgoing
end Reduction
