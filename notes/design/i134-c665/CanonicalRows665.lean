import LabelDecode664
open Dots.I134.C664

namespace Dots.I134.C665

/-- A finite closed row of exact source label spellings. Order and repetition
do not change member tests. No inference variable or open row is modeled. -/
abbrev Row := List String

def encoded (r : Row) : List Nat := r.map originalLabelFormula

def Includes (lower upper : Row) : Prop :=
  ∀ n ∈ lower, n ∈ upper

def checkInclusion (lower upper : List Nat) : Bool :=
  lower.all (fun n => upper.contains n)

theorem check_code_iff (lower upper : List Nat) :
    checkInclusion lower upper = true ↔ ∀ n ∈ lower, n ∈ upper := by
  simp [checkInclusion, List.all_eq_true]

theorem original_code_membership (n : String) (r : Row) :
    originalLabelFormula n ∈ encoded r ↔ n ∈ r := by
  unfold encoded
  simp [List.mem_map, canonical_labels_same_iff]

theorem check_source_covariant (lower upper : Row) :
    checkInclusion (encoded lower) (encoded upper) = true ↔ Includes lower upper := by
  rw [check_code_iff]
  constructor
  · intro h n mem
    exact (original_code_membership n upper).mp
      (h _ ((original_code_membership n lower).mpr mem))
  · intro h key mem
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp mem
    exact (original_code_membership n upper).mpr (h n hn)

def decodeRow (codes : List Nat) : Option Row :=
  codes.mapM decodeLabel

theorem decodeRow_of_encoded (r : Row) : decodeRow (encoded r) = some r := by
  induction r with
  | nil => rfl
  | cons n ns ih =>
    simp [decodeRow, encoded, decodeLabel_of_source] at ih ⊢
    rw [ih]
    rfl

theorem decodeRow_to_encoded (codes : List Nat) (r : Row)
    (h : decodeRow codes = some r) : encoded r = codes := by
  induction codes generalizing r with
  | nil =>
      have eq : ([] : Row) = r := Option.some.inj h
      subst r
      rfl
  | cons k ks ih =>
      have step : decodeRow (k :: ks) =
          (do let a ← decodeLabel k; let as ← decodeRow ks; pure (a::as)) := by
        simp [decodeRow, List.mapM_cons]
      rw [step] at h
      cases ek : decodeLabel k with
      | none => simp [ek] at h
      | some name =>
        cases es : decodeRow ks with
        | none => simp [ek, es] at h
        | some names =>
          simp [ek, es] at h
          subst r
          have q := (decodeLabel_exact k name).mp ek
          change originalLabelFormula name :: encoded names = k :: ks
          rw [q, ih names es]

def validateInclusion (lower upper : List Nat) : Bool :=
  match decodeRow lower,decodeRow upper with
  | some _, some _ => checkInclusion lower upper
  | _,_ => false

/-- On completely decoded rows the result is the claimed ordering; neither
a malformed low code nor a malformed *unused* high code is silently erased. -/
theorem validate_iff (lower upper : List Nat) :
    validateInclusion lower upper = true ↔
      ∃ l u, encoded l = lower ∧ encoded u = upper ∧ Includes l u := by
  constructor
  · intro h
    unfold validateInclusion at h
    split at h
    next l u hl hu =>
      have el := decodeRow_to_encoded lower l hl
      have eu := decodeRow_to_encoded upper u hu
      exact ⟨l,u,el,eu,(check_source_covariant l u).mp (by rwa [el,eu])⟩
    next => contradiction
  · rintro ⟨l,u,rfl,rfl,h⟩
    simp [validateInclusion, decodeRow_of_encoded, (check_source_covariant l u).mpr h]

theorem inclusion_composes (l m u : Row) (h₁ : Includes l m) (h₂ : Includes m u) :
    Includes l u := fun n hn => h₂ n (h₁ n hn)

theorem genuine_inclusion_not_literal_equality :
    Includes ["E"] ["F","E"] ∧ ¬ Includes ["F","E"] ["E"] := by
  simp [Includes]

/-- One possible independent receipt for a name already resolved by the
caller. The path is part of the receipt, not inferred by the decoder. -/
structure FamilyAddress where
  declaringPath : String
  spelling : String
  deriving DecidableEq, Repr

def addressCode (a : FamilyAddress) : Nat × Nat :=
  (originalLabelFormula a.declaringPath, originalLabelFormula a.spelling)

def decodeAddress (k : Nat × Nat) : Option FamilyAddress := do
  let p ← decodeLabel k.1
  let n ← decodeLabel k.2
  return ⟨p,n⟩

theorem decode_address_exact (a : FamilyAddress) :
    decodeAddress (addressCode a) = some a := by
  cases a
  simp [decodeAddress,addressCode,decodeLabel_of_source]

theorem address_equality_exact (a b : FamilyAddress) :
    addressCode a = addressCode b ↔ a = b := by
  constructor
  · intro h
    have j := congrArg decodeAddress h
    simpa only [decode_address_exact, Option.some.injEq] using j
  · intro h
    rw [h]

theorem bare_same_label_does_not_imply_resolved_family :
    let a : FamilyAddress := ⟨"first.yu","E"⟩
    let b : FamilyAddress := ⟨"second.yu","E"⟩
    originalLabelFormula a.spelling = originalLabelFormula b.spelling ∧
      addressCode a ≠ addressCode b := by
  intro a b
  refine ⟨rfl, fun h => ?_⟩
  have j := (address_equality_exact a b).mp h
  exact absurd (congrArg FamilyAddress.declaringPath j) (by decide)

#print axioms check_code_iff
#print axioms original_code_membership
#print axioms check_source_covariant
#print axioms decodeRow_of_encoded
#print axioms decodeRow_to_encoded
#print axioms validate_iff
#print axioms inclusion_composes
#print axioms genuine_inclusion_not_literal_equality
#print axioms decode_address_exact
#print axioms address_equality_exact
#print axioms bare_same_label_does_not_imply_resolved_family

end Dots.I134.C665
