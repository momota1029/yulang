import LiteralOpen667

namespace Dots.I137.C667.Mask
open Dots.I137.C667.Quotes Dots.I137.C666.DocJudge

structure Range where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

inductive Relation where
  | outside | inside | crossing
  deriving DecidableEq, Repr

def classify (claimed token : Range) : Relation :=
  if token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo then .outside
  else if claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi then .inside
  else .crossing

theorem classify_outside_exact (claimed token : Range) :
    classify claimed token = .outside ↔ token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo := by
  by_cases h : token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo
  · simp [classify,h]
  · by_cases p : claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi <;> simp [classify,h,p]

theorem classify_positive_inside (claimed token : Range)
    (width : token.lo < token.hi) :
    classify claimed token = .inside ↔ claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi := by
  by_cases h : token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo
  · have none : ¬ (claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi) := by
      rintro ⟨a,b⟩
      rcases h with l|r <;> omega
    simp [classify,h,none]
  · by_cases p : claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi <;> simp [classify,h,p]

theorem classify_crossing_exact (claimed token : Range) :
    classify claimed token = .crossing ↔
    ¬(token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo) ∧
    ¬(claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi) := by
  by_cases h : token.hi ≤ claimed.lo ∨ claimed.hi ≤ token.lo <;>
    by_cases p : claimed.lo ≤ token.lo ∧ token.hi ≤ claimed.hi <;> simp [classify,h,p]

def shift (k : Nat) (r : Range) : Range := ⟨k+r.lo,k+r.hi⟩

theorem classify_origin_invariant (k : Nat) (claimed token : Range) :
    classify (shift k claimed) (shift k token) = classify claimed token := by
  simp [classify,shift]

def occursAt (raw needle : List UInt8) (i : Nat) : Prop :=
  needle ≠ [] ∧ i+needle.length ≤ raw.length ∧ (raw.drop i).take needle.length = needle

instance (raw needle : List UInt8) (i : Nat) : Decidable (occursAt raw needle i) := by
  unfold occursAt
  infer_instance

def candidateRange (needle : List UInt8) (i : Nat) : Range :=
  ⟨i,i+needle.length⟩

def candidates (raw needle : List UInt8) : List Nat :=
  (List.range raw.length).filter (fun i => decide (occursAt raw needle i))

def outsideCandidates (raw needle : List UInt8) (claimed : Range) : List Nat :=
  (candidates raw needle).filter (fun i => classify claimed (candidateRange needle i) == .outside)

theorem candidates_exact (raw needle : List UInt8) (i : Nat) :
    i ∈ candidates raw needle ↔ occursAt raw needle i := by
  simp only [candidates,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · exact And.right
  · intro a
    have positive : 0 < needle.length := List.length_pos_iff.mpr a.1
    exact ⟨by have b := a.2.1; omega,a⟩

theorem outside_candidates_exact (raw needle : List UInt8) (claimed : Range) (i : Nat) :
    i ∈ outsideCandidates raw needle claimed ↔
      occursAt raw needle i ∧
      (i+needle.length ≤ claimed.lo ∨ claimed.hi ≤ i) := by
  simp [outsideCandidates,candidates_exact,classify_outside_exact,candidateRange]

theorem fully_inside_never_outside (raw needle : List UInt8) (claimed : Range) (i : Nat)
    (positive : needle ≠ []) (lo : claimed.lo ≤ i) (hi : i+needle.length ≤ claimed.hi) :
    i ∉ outsideCandidates raw needle claimed := by
  intro member
  obtain ⟨_,away⟩ := (outside_candidates_exact _ _ _ _).mp member
  have length : 0 < needle.length := List.length_pos_iff.mpr positive
  rcases away with h|h <;> omega

def completeLiteralRange (origin : Nat) (suffix : String) : Option Range :=
  match fromOpener suffix.toList with
  | some p => if p.kind = .closed then some ⟨origin,origin+utf8Width p.owned⟩ else none
  | none => none

theorem complete_literal_requires_clean_result (origin : Nat) (s : String) (r : Range)
    (h : completeLiteralRange origin s = some r) :
    ∃ p, fromOpener s.toList = some p ∧ p.kind = .closed ∧
      r = ⟨origin,origin+utf8Width p.owned⟩ := by
  unfold completeLiteralRange at h
  split at h
  · rename_i p e
    split at h
    · rename_i close
      exact ⟨p,e,close,(Option.some.inj h).symm⟩
    · contradiction
  · contradiction

#print axioms classify_outside_exact
#print axioms classify_positive_inside
#print axioms classify_crossing_exact
#print axioms classify_origin_invariant
#print axioms candidates_exact
#print axioms outside_candidates_exact
#print axioms fully_inside_never_outside
#print axioms complete_literal_requires_clean_result

end Dots.I137.C667.Mask
