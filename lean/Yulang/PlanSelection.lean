import Yulang.PlanDecision

/-!
Test selection in Graph::project_region. Each candidate supplies its row,
an optional consumer with the receiver and inner permission, and the handled
keys in iteration order. The caller supplies the candidate region and these
local observations. The dynamic guard runs before discarding endpoints.
-/
namespace Yulang.PlanSelection

open PlanDecision (Test)

abbrev Mask := Option (List Nat)
abbrev Key := Nat × Nat
abbrev Candidate := Nat × Option (Nat × Mask) × List Key
abbrev Result := Option (List Nat × List Test)

/-- Glob is none. Hidden and Only([]) both permit no parent. -/
def allows (mask : Mask) (parent : Nat) : Bool :=
  match mask with
  | none => true
  | some ids => ids.contains parent

def intersect : Mask → Mask → Mask
  | none, inner => inner
  | mask, none => mask
  | some left, some right => some (left.filter right.contains)

def removed (mask : Mask) (keys : List Key) := keys.filter fun key => allows mask key.1

private def select (mask : Mask) (sources : List Nat) (to : Nat) (c : Candidate) :
    Option (Nat × Test) :=
  if c.1 = to ∨ c.1 ∈ sources then none
  else match c.2.1 with
    | some (receiver, inner) => some (c.1, .consume receiver (intersect mask inner))
    | none =>
      let keys := removed mask c.2.2
      if keys.isEmpty then none else some (c.1, .remove keys)

private def equal : Test → Test → Bool
  | .copy, .copy => true
  | .remove a, .remove b => a == b
  | .consume r a, .consume s b => r == s && a == b
  | _, _ => false

local instance : BEq Test := ⟨equal⟩
local instance : LawfulBEq Test where
  rfl := by intro a; change equal a a = true; cases a <;> simp [equal]
  eq_of_beq := by
    intro a b
    change equal a b = true → a = b
    cases a <;> cases b <;> simp [equal]

private def same (a b : List (Nat × Test)) : Bool := a.all b.contains && b.all a.contains

private def dynamic (candidates : List Candidate) := candidates.any fun c => c.2.1.isSome

/-- The output test has no corresponding cut row. The remaining tests
align one-to-one with the strictly increasing cut rows. -/
def check (candidates : List Candidate) (mask : Mask) (required : Bool) (sources : List Nat)
    (to : Nat) (actual : Result) : Bool :=
  decide (candidates.map Prod.fst).Nodup &&
  match actual with
  | none => required && !dynamic candidates
  | some (cuts, .copy :: tests) =>
    (!required || dynamic candidates) &&
    decide (cuts.Pairwise (· < ·)) && cuts.length == tests.length &&
    same (cuts.zip tests) (candidates.filterMap (select mask sources to))
  | _ => false

def Dynamic (candidates : List Candidate) : Prop :=
  ∃ i receiver inner keys, (i, some (receiver, inner), keys) ∈ candidates

/-- A handled key is eligible only at a site without a consumer. -/
def Selected (candidates : List Candidate) (mask : Mask) (sources : List Nat) (to i : Nat)
    (test : Test) : Prop :=
  i ≠ to ∧ i ∉ sources ∧
    ((∃ receiver inner keys, (i, some (receiver, inner), keys) ∈ candidates ∧
      test = .consume receiver (intersect mask inner)) ∨
     (∃ keys, (i, none, keys) ∈ candidates ∧ removed mask keys ≠ [] ∧
      test = .remove (removed mask keys)))

variable {candidates : List Candidate} {mask : Mask} {required : Bool}
    {sources cuts : List Nat} {to i : Nat} {tests : List Test} {actual : Result}

theorem intersect_iff (mask inner : Mask) (parent : Nat) :
    allows (intersect mask inner) parent = true ↔
      allows mask parent = true ∧ allows inner parent = true := by
  cases mask <;> cases inner <;> simp [allows, intersect]

theorem removed_iff (mask : Mask) (keys : List Key) (key : Key) :
    key ∈ removed mask keys ↔ key ∈ keys ∧ allows mask key.1 = true :=
  List.mem_filter

private theorem dynamic_iff : dynamic candidates = true ↔ Dynamic candidates := by
  simp only [dynamic, List.any_eq_true, Option.isSome_iff_exists, Dynamic]
  constructor
  · rintro ⟨⟨i, opt, keys⟩, mem, ⟨r, inner⟩, rfl⟩
    exact ⟨i, r, inner, keys, mem⟩
  · rintro ⟨i, r, inner, keys, mem⟩
    exact ⟨_, mem, _, rfl⟩

private theorem same_iff {a b : List (Nat × Test)} :
    same a b = true ↔ ∀ i t, (i, t) ∈ a ↔ (i, t) ∈ b := by
  simp only [same, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h i t => ⟨h.1 (i, t), h.2 (i, t)⟩,
    fun h => ⟨fun p => (h p.1 p.2).mp, fun p => (h p.1 p.2).mpr⟩⟩

private theorem select_iff {t : Test} :
    (i, t) ∈ candidates.filterMap (select mask sources to) ↔
      Selected candidates mask sources to i t := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨j, opt, keys⟩, mem, eq⟩
    simp only [select] at eq
    split at eq
    · contradiction
    · next valid =>
      obtain ⟨ne, outside⟩ := not_or.mp valid
      cases opt with
      | some pair =>
        obtain ⟨r, inner⟩ := pair
        cases eq
        exact ⟨ne, outside, .inl ⟨r, inner, keys, mem, rfl⟩⟩
      | none =>
        simp only [List.isEmpty_iff] at eq
        split at eq
        · contradiction
        · next nonempty =>
          cases eq
          exact ⟨ne, outside, .inr ⟨keys, mem, nonempty, rfl⟩⟩
  · rintro ⟨ne, outside, consumer | removal⟩
    · obtain ⟨r, inner, keys, mem, rfl⟩ := consumer
      exact ⟨_, mem, by simp [select, ne, outside]⟩
    · obtain ⟨keys, mem, nonempty, rfl⟩ := removal
      exact ⟨_, mem, by simp [select, ne, outside, nonempty]⟩

def Spec (candidates : List Candidate) (mask : Mask) (required : Bool)
    (sources : List Nat) (to : Nat) : Result → Prop
  | none => required = true ∧ ¬Dynamic candidates
  | some (cuts, tests) =>
    (required = false ∨ Dynamic candidates) ∧ cuts.Pairwise (· < ·) ∧
    ∃ rest, tests = .copy :: rest ∧ cuts.length = rest.length ∧
      ∀ i t, (i, t) ∈ cuts.zip rest ↔ Selected candidates mask sources to i t

/-- Characterize both success and rejection, including duplicate candidate
rows, missing or additional tests, and missing or additional cuts. -/
theorem check_iff :
    check candidates mask required sources to actual = true ↔
      (candidates.map Prod.fst).Nodup ∧ Spec candidates mask required sources to actual := by
  match actual with
  | none =>
    simp only [check, Spec, Bool.and_eq_true_iff, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, dynamic_iff]
  | some (_, []) => simp [check, Spec]
  | some (_, t :: _) =>
    cases t <;> simp [check, Spec, dynamic_iff, same_iff, -List.mem_filterMap, select_iff, and_assoc]

theorem none_of_check (h : check candidates mask required sources to actual = true) :
    actual = none ↔ required = true ∧ ¬Dynamic candidates := by
  have spec := (check_iff.mp h).2
  cases actual with
  | none => exact iff_of_true rfl spec
  | some pair =>
    obtain ⟨xs, ts⟩ := pair
    refine ⟨by simp, ?_⟩
    rintro ⟨rfl, no⟩
    exact False.elim (no (spec.1.resolve_left (by decide)))

theorem tests_of_check
    (h : check candidates mask required sources to (some (cuts, tests)) = true) :
    (required = false ∨ Dynamic candidates) ∧ cuts.Pairwise (· < ·) ∧
    ∃ rest, tests = .copy :: rest ∧ cuts.length = rest.length ∧
      ∀ i t, (i, t) ∈ cuts.zip rest ↔ Selected candidates mask sources to i t :=
  (check_iff.mp h).2

/-- Offsets in the test list include the leading copy. -/
theorem test_iff (h : check candidates mask required sources to (some (cuts, tests)) = true)
    (i : Nat) (test : Test) :
    (∃ n : Nat, cuts[n]? = some i ∧ tests[n + 1]? = some test) ↔
      Selected candidates mask sources to i test := by
  obtain ⟨_, _, rest, rfl, _, exactTests⟩ := tests_of_check h
  rw [← exactTests, List.mem_iff_getElem?]
  simp only [List.getElem?_cons_succ, List.zip_eq_zipWith, List.getElem?_zipWith]
  apply exists_congr
  intro n
  cases cuts[n]? <;> cases rest[n]? <;> simp

theorem cuts_iff (h : check candidates mask required sources to (some (cuts, tests)) = true)
    (i : Nat) :
    i ∈ cuts ↔ i ≠ to ∧ i ∉ sources ∧
      ((∃ r inner keys, (i, some (r, inner), keys) ∈ candidates) ∨
       (∃ keys, (i, none, keys) ∈ candidates ∧ ∃ k ∈ keys, allows mask k.1 = true)) := by
  obtain ⟨_, _, rest, _, len, exactTests⟩ := tests_of_check h
  have paired : i ∈ cuts ↔ ∃ t, Selected candidates mask sources to i t := by
    have eq := List.map_fst_zip (Nat.le_of_eq len)
    rw [← eq, List.mem_map]
    constructor
    · rintro ⟨⟨_, t⟩, mem, rfl⟩
      exact ⟨t, (exactTests _ _).mp mem⟩
    · rintro ⟨t, selected⟩
      exact ⟨_, (exactTests _ _).mpr selected, rfl⟩
  rw [paired]
  constructor
  · rintro ⟨_, ne, outside, consumer | removal⟩
    · obtain ⟨r, inner, keys, mem, _⟩ := consumer
      exact ⟨ne, outside, .inl ⟨r, inner, keys, mem⟩⟩
    · obtain ⟨keys, mem, nonempty, _⟩ := removal
      obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨ne, outside, .inr ⟨keys, mem, k, (removed_iff _ _ _).mp hk⟩⟩
  · rintro ⟨ne, outside, consumer | removal⟩
    · obtain ⟨r, inner, keys, mem⟩ := consumer
      exact ⟨_, ne, outside, .inl ⟨r, inner, keys, mem, rfl⟩⟩
    · obtain ⟨keys, mem, k, hk⟩ := removal
      have nonempty : removed mask keys ≠ [] := by
        intro empty
        have kept := (removed_iff mask keys k).mpr hk
        rw [empty] at kept
        contradiction
      exact ⟨_, ne, outside, .inr ⟨keys, mem, nonempty, rfl⟩⟩

end Yulang.PlanSelection
