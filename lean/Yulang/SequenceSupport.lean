import Yulang.ArrayVariance

/-!
# Constructor constraints on the support of a sequence graph

List ≤ Array is forbidden. A positive List therefore travels forward
and a negative Array backward. This is a judgement about heads only.
Invariant element constraints and numeric components have their own
rules. Positive summaries also retain literal and producer information.
-/
namespace Yulang.UnifiedInference.SequenceSupport

open ArrayVariance

variable {I J : Type} {edge : I → I → Prop}

/-- Paths include the seed itself. -/
inductive Path (edge : I → I → Prop) (a : I) : I → Prop where
  | nil : Path edge a a
  | step {b c} : Path edge a b → edge b c → Path edge a c

theorem Path.append {a b c : I} (h : Path edge a b) (k : Path edge b c) :
    Path edge a c := by
  induction k with
  | nil => exact h
  | step _ e ih => exact .step ih e

def Forward (edge : I → I → Prop) (seed : I → Prop) (i : I) :=
  ∃ j, seed j ∧ Path edge j i

def Backward (edge : I → I → Prop) (seed : I → Prop) (i : I) :=
  ∃ j, seed j ∧ Path edge i j

def Solves (edge : I → I → Prop) (list array : I → Prop) (s : I → Kind) :=
  (∀ i, list i → s i = .list) ∧ (∀ i, array i → s i = .array) ∧
  (∀ i j, edge i j → allows (s i) (s j) = true)

variable {list array : I → Prop}

theorem upward {s : I → Kind} (ok : Solves edge list array s)
    {i j : I} (p : Path edge i j) (h : s i = .list) : s j = .list := by
  induction p with
  | nil => exact h
  | @step b c _ e ih =>
    have := ok.2.2 _ _ e
    cases k : s c <;> simp_all [allows]

theorem conflict_iff :
    (∃ s, Solves edge list array s) ↔
    ∀ i, Forward edge list i → ¬Backward edge array i := by
  classical
  constructor
  · rintro ⟨s, ok⟩ i ⟨l, hl, pl⟩ ⟨r, hr, pr⟩
    have v := upward ok (pl.append pr) (ok.1 _ hl)
    rw [ok.2.1 r hr] at v
    cases v
  · intro h
    refine ⟨fun i => if Forward edge list i then .list else .array, ?_, ?_, ?_⟩
    · intro i hi
      exact ite_eq_left ⟨i, hi, .nil⟩
    · intro i hi
      exact ite_eq_right (fun f => h i f ⟨i, hi, .nil⟩)
    · intro i j e
      by_cases f : Forward edge list i
      · have fj : Forward edge list j := by
          obtain ⟨l, hl, p⟩ := f
          exact ⟨l, hl, p.step e⟩
        simp [allows, fj]
      · by_cases g : Forward edge list j <;> simp [allows, f, g]

/-- In the sparse table a stale index may point anywhere. A reverse
check suffices when each entered key has its current index installed. -/
theorem lookup (key : J → I) (index : I → Option J)
    (written : ∀ j, index (key j) = some j) (i : I) :
    (∃ j, index i = some j ∧ key j = i) ↔ ∃ j, key j = i := by
  constructor
  · rintro ⟨j, _, h⟩; exact ⟨j, h⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, written j, rfl⟩

variable (key : J → I) (unique : ∀ a b, key a = key b → a = b)
  (closed : ∀ i j, edge i j → (∃ a, key a = i) ∧ (∃ b, key b = j))

def links (edge : I → I → Prop) (key : J → I) (a b : J) := edge (key a) (key b)

include unique closed in
theorem paths (a b : J) : Path (links edge key) a b ↔ Path edge (key a) (key b) := by
  constructor
  · intro p
    induction p with
    | nil => exact .nil
    | step _ e ih => exact .step ih e
  · intro p
    generalize h : key b = y at p
    induction p generalizing b with
    | nil => rw [unique _ _ h]; exact .nil
    | step _ e ih =>
      obtain ⟨m, hm⟩ := (closed _ _ e).1
      exact (ih m hm).step (by unfold links; rw [hm, h]; exact e)

variable (seed : I → Prop) (present : ∀ i, seed i → ∃ k, key k = i)

include unique closed present in
theorem forward (i : J) :
    Forward (links edge key) (seed ∘ key) i ↔ Forward edge seed (key i) := by
  constructor
  · rintro ⟨m, hs, p⟩
    exact ⟨_, hs, (paths key unique closed m i).mp p⟩
  · rintro ⟨m, hs, p⟩
    obtain ⟨k, rfl⟩ := present _ hs
    exact ⟨k, hs, (paths key unique closed k i).mpr p⟩

include unique closed present in
theorem backward (i : J) :
    Backward (links edge key) (seed ∘ key) i ↔ Backward edge seed (key i) := by
  constructor
  · rintro ⟨m, hs, p⟩
    exact ⟨_, hs, (paths key unique closed i m).mp p⟩
  · rintro ⟨m, hs, p⟩
    obtain ⟨k, rfl⟩ := present _ hs
    exact ⟨k, hs, (paths key unique closed i k).mpr p⟩

include closed present in
theorem active (i : I) (p : Forward edge seed i) : ∃ k, key k = i := by
  obtain ⟨j, hj, path⟩ := p
  cases path with
  | nil => exact present _ hj
  | step _ e => exact (closed _ _ e).2

include unique closed in
theorem sparse (sl : ∀ i, list i → ∃ k, key k = i)
    (sa : ∀ i, array i → ∃ k, key k = i) :
    (∃ s, Solves (links edge key) (list ∘ key) (array ∘ key) s) ↔
    ∃ s, Solves edge list array s := by
  rw [conflict_iff, conflict_iff]
  constructor
  · intro h i f b
    obtain ⟨j, rfl⟩ := active key closed list sl i f
    exact h j ((forward key unique closed list sl j).mpr f)
      ((backward key unique closed array sa j).mpr b)
  · intro h j f b
    exact h _ ((forward key unique closed list sl j).mp f)
      ((backward key unique closed array sa j).mp b)

/-- Joining a demanded List interface is distinct from receiving a List
producer. The latter is needed for reference back edges. -/
inductive Offer where
  | empty | literal | array | openList | producedList
  deriving DecidableEq

inductive Tag where
  | literal | array | list
  deriving DecidableEq

def Offer.visible : Offer → Option Tag
  | .empty => none
  | .literal => some .literal
  | .array => some .array
  | .openList | .producedList => some .list

def Offer.supplied (a : Offer) := decide (a = .producedList)

def merge (x y : Offer) := if x.ctorIdx < y.ctorIdx then y else x

def combine : Option Tag → Option Tag → Option Tag
  | none, y => y
  | x, none => x
  | some .list, _ | _, some .list => some .list
  | some .literal, some .literal => some .literal
  | _, _ => some .array

theorem producer (x y : Offer) :
    (merge x y).visible = combine x.visible y.visible ∧
    (merge x y).supplied = (x.supplied || y.supplied) := by
  cases x <;> cases y <;> decide

end Yulang.UnifiedInference.SequenceSupport
