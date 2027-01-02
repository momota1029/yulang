import Std

/-!
Keys are stable allocation identities in one immutable snapshot. An absent
cell models an expired weak target. The payload can contain a binding slot
and its value, as in Yuami.Replay. Every observable edge must be listed,
including weak reads made by clients outside the retained graph. The model
assumes no identity reuse, finalizer effects or reference-count observations.
-/
namespace Yuami.Retention

abbrev Heap (V : Type) := Nat → Option V
abbrev Marks := Nat → Bool

structure Graph where
  root : Nat → Prop
  strong : Nat → Nat → Prop
  weak : Nat → Nat → Prop
  external : Nat → Prop

variable {V : Type} {g : Graph} {h : Heap V} {keep : Marks}

def sweep (h : Heap V) (keep : Marks) : Heap V :=
  fun i => if keep i then h i else none

/-- A query can reach an expired target. Only a live owner can be followed. -/
inductive Query (g : Graph) (h : Heap V) : Nat → Prop where
  | root {i} : g.root i → Query g h i
  | external {i} : g.external i → Query g h i
  | follow {i j v} : Query g h i → h i = some v →
      (g.strong i j ∨ g.weak i j) → Query g h j

structure Strong (g : Graph) (keep : Marks) : Prop where
  root : ∀ {i}, g.root i → keep i = true
  closed : ∀ {i j}, keep i = true → g.strong i j → keep j = true

structure Safe (g : Graph) (h : Heap V) (keep : Marks) : Prop extends Strong g keep where
  external : ∀ {j v}, g.external j → h j = some v → keep j = true
  weak : ∀ {i j v}, keep i = true → g.weak i j → h j = some v → keep j = true

theorem marked (ok : Safe g h keep) {j v} (q : Query g h j) (live : h j = some v) :
    keep j = true := by
  induction q generalizing v with
  | root r => exact ok.root r
  | external e => exact ok.external e live
  | follow _ owner edge ih =>
    have retained := ih owner
    cases edge with
    | inl s => exact ok.closed retained s
    | inr w => exact ok.weak retained w live

/-- Every observed upgrade returns the same identity and payload or remains expired. -/
theorem observe (ok : Safe g h keep) {j} (q : Query g h j) :
    sweep h keep j = h j := by
  cases live : h j with
  | none =>
    unfold sweep
    split
    · exact live
    · rfl
  | some v =>
    rw [sweep, marked ok q live]
    exact live

/-- Apply to the old read path in Replay.replay, including missing cells. -/
theorem log (ok : Safe g h keep) (ids : List Nat)
    (covered : ∀ i, i ∈ ids → Query g h i) :
    ids.map (sweep h keep) = ids.map h := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    rw [List.map_cons, List.map_cons, observe ok (covered i (.head _)),
        ih (fun j hj => covered j (.tail _ hj))]

/-- A root can observe a node whose last owner is otherwise disposable. -/
theorem strongOnly :
    let graph : Graph := ⟨(· = 0), fun _ _ => False,
      fun i j => i = 0 ∧ j = 1, fun _ => False⟩
    let heap : Heap Nat := fun i => some i
    let marks : Marks := fun i => i == 0
    Strong graph marks ∧ Query graph heap 1 ∧ sweep heap marks 1 ≠ heap 1 := by
  refine ⟨⟨?_, fun _ f => False.elim f⟩, .follow (.root (i := 0) rfl) rfl (.inr ⟨rfl,rfl⟩), ?_⟩
  · intro i hi
    change i = 0 at hi
    rw [hi]
    rfl
  · intro eq
    change (none : Option Nat) = some 1 at eq
    cases eq

variable {M A : Type}

def inspect (eligible : M → Bool) (guard : V → A) (e : M × Option V) : M × Option A :=
  (e.1, if eligible e.1 then e.2.map guard else none)

def prune (eligible : M → Bool) (e : M × Option V) : M × Option V :=
  (e.1, if eligible e.1 then e.2 else none)

/-- Eligibility is determined entirely by retained metadata. Every entry
keeps its position. Ownership changes must still satisfy Safe separately. -/
theorem rejected (eligible : M → Bool) (guard : V → A) (entries : List (M × Option V)) :
    (entries.map (prune eligible)).map (inspect eligible guard) =
      entries.map (inspect eligible guard) := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    have one : inspect eligible guard (prune eligible e) = inspect eligible guard e := by
      unfold inspect prune
      cases eligible e.1 <;> rfl
    rw [List.map_cons, List.map_cons, List.map_cons, one, ih]

#print axioms marked
#print axioms observe
#print axioms log
#print axioms strongOnly
#print axioms rejected
end Yuami.Retention

namespace Yuami.Visits

-- Number visits before removing absent records. Replay consumes one record
-- only when its stored visit agrees with the current one.
variable {A : Type}

def pack (i : Nat) : List (Option A) → List (Nat × A)
  | [] => []
  | none :: tail => pack (i+1) tail
  | some a :: tail => (i,a) :: pack (i+1) tail

def next (i : Nat) (records : List (Nat × A)) : Option A × List (Nat × A) :=
  match records with
  | [] => (none, [])
  | (k,a) :: tail => if k = i then (some a, tail) else (none, records)

def read (i : Nat) (records : List (Nat × A)) : Nat → List (Option A)
  | 0 => []
  | n+1 =>
    let (x, rest) := next i records
    x :: read (i+1) rest n

theorem lower (i : Nat) (xs : List (Option A)) (p : Nat × A) (seen : p ∈ pack i xs) :
    i ≤ p.1 := by
  induction xs generalizing i with
  | nil => rw [pack] at seen; cases seen
  | cons a xs ih =>
    cases a with
    | none => exact Nat.le_trans (Nat.le_succ i) (ih (i+1) seen)
    | some a =>
      rw [pack] at seen
      cases seen with
      | head => exact Nat.le_refl i
      | tail _ later => exact Nat.le_trans (Nat.le_succ i) (ih (i+1) later)

theorem gap (i : Nat) (xs : List (Option A)) :
    next i (pack (i+1) xs) = (none, pack (i+1) xs) := by
  cases h : pack (i+1) xs with
  | nil => rfl
  | cons p tail =>
    have bound := lower (i+1) xs p (by rw [h]; exact .head _)
    rcases p with ⟨k,a⟩
    have ne : k ≠ i := by
      intro eq
      change i + 1 ≤ k at bound
      rw [eq] at bound
      exact Nat.not_succ_le_self i bound
    rw [next, ite_eq_right ne]

theorem replay (i : Nat) (xs : List (Option A)) :
    read i (pack i xs) xs.length = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | none =>
      rw [List.length_cons, pack, read, gap]
      exact congrArg (List.cons none) (ih (i+1))
    | some a =>
      rw [List.length_cons, pack, read, next, ite_eq_left rfl]
      exact congrArg (List.cons (some a)) (ih (i+1))

#print axioms lower
#print axioms gap
#print axioms replay
end Yuami.Visits

namespace Yuami.Dependencies

-- "needs i j" must mean that replay of i requires replay of j.
-- Seeing a weak link at the time of recording does not prove that premise.
variable {eligible : Nat → Prop} {needs : Nat → Nat → Prop}

inductive Blocked (eligible : Nat → Prop) (needs : Nat → Nat → Prop) : Nat → Prop where
  | veto {i} : ¬ eligible i → Blocked eligible needs i
  | via {i j} : needs i j → Blocked eligible needs j → Blocked eligible needs i

def Closed (eligible : Nat → Prop) (needs : Nat → Nat → Prop) (s : Nat → Prop) :=
  (∀ i, s i → eligible i) ∧ (∀ i j, s i → needs i j → s j)

theorem greatest (decideEligible : DecidablePred eligible) :
    Closed eligible needs (fun i => ¬ Blocked eligible needs i) ∧
    ∀ s, Closed eligible needs s → ∀ i, s i → ¬ Blocked eligible needs i := by
  constructor
  · constructor
    · intro i ok
      cases decideEligible i with
      | isTrue h => exact h
      | isFalse h => exact False.elim (ok (.veto h))
    · intro i j ok dep bad
      exact ok (.via dep bad)
  · intro s valid i good bad
    induction bad with
    | veto no => exact no (valid.1 _ good)
    | via dep _ ih => exact ih (valid.2 _ _ good dep)

#print axioms greatest
end Yuami.Dependencies
