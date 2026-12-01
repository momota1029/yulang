import Yulang.GeneralDeclarativeI65I74G07CheckedFastC415Packet515

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Walk)

def wordUnionOfRows515 (row : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: as => row a ||| wordUnionOfRows515 row as

theorem a_union_bit_comes_from_an_actual_listed_row515
    (row : Nat → Nat) (keys : List Nat) (i : Nat) :
    (wordUnionOfRows515 row keys).testBit i = true ↔
      ∃ a, a ∈ keys ∧ (row a).testBit i = true := by
  induction keys with
  | nil => simp [wordUnionOfRows515]
  | cons a as ih =>
    simp only [wordUnionOfRows515,Nat.testBit_or,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨k,inside,bit⟩)
      · exact ⟨a,.inl rfl,h⟩
      · exact ⟨k,.inr inside,bit⟩
    · rintro ⟨k,eq|hit,bit⟩
      · subst k; exact .inl bit
      · exact .inr ⟨k,hit,bit⟩

def edgesFromIncomingRows515 (incoming : Nat → List Nat) : Graph :=
  fun a b => (incoming b).contains a

/-- Values supplied at every actual predecessor, in addition to the target's own bits. -/
def localDagWordEquation515 (incoming : Nat → List Nat) (own words : Nat → Nat) (a : Nat) : Prop :=
  words a = own a ||| wordUnionOfRows515 words (incoming a)

theorem each_bit_in_a_verified_DAG_word_is_exactly_carried_by_a_real_path515
    (scope : List Nat) (incoming : Nat → List Nat) (rank own words : Nat → Nat)
    (supported : ∀ b ∈ scope, ∀ a ∈ incoming b, a ∈ scope)
    (rightSupported : ∀ a b, a ∈ incoming b → b ∈ scope)
    (strict : ∀ b ∈ scope, ∀ a ∈ incoming b, rank a < rank b)
    (equations : ∀ a ∈ scope, localDagWordEquation515 incoming own words a)
    (target bit : Nat) (targetHere : target ∈ scope) :
    (words target).testBit bit = true ↔
      ∃ origin, (origin = target ∨ Walk (edgesFromIncomingRows515 incoming) origin target) ∧
        (own origin).testBit bit = true := by
  have read (q : Nat) (qHere : q ∈ scope) :
      (words q).testBit bit = true ↔ (own q).testBit bit = true ∨
        ∃ a, a ∈ incoming q ∧ (words a).testBit bit = true := by
    rw [show words q = own q ||| wordUnionOfRows515 words (incoming q) from equations q qHere,
      Nat.testBit_or,Bool.or_eq_true,a_union_bit_comes_from_an_actual_listed_row515]
  have sound : ∀ k : Nat, ∀ q, rank q = k → q ∈ scope →
      (words q).testBit bit = true →
        ∃ origin, (origin = q ∨ Walk (edgesFromIncomingRows515 incoming) origin q) ∧
          (own origin).testBit bit = true := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro q eq qHere one
      rcases (read q qHere).mp one with same | ⟨a,inside,passed⟩
      · exact ⟨q,.inl rfl,same⟩
      · have aq : rank a < k := eq ▸ (strict q qHere a inside)
        obtain ⟨origin,what,old⟩ := ih (rank a) aq a rfl (supported q qHere a inside) passed
        have link : Walk (edgesFromIncomingRows515 incoming) a q :=
          .step (List.contains_iff_mem.mpr inside)
        rcases what with rfl | before
        · exact ⟨_,.inr link,old⟩
        · exact ⟨origin,.inr (.along before link),old⟩
  have propagate {a b : Nat} (path : Walk (edgesFromIncomingRows515 incoming) a b) :
      (words a).testBit bit = true → (words b).testBit bit = true := by
    induction path with
    | @step a b edge =>
      intro oneBit
      have hit : a ∈ incoming b := List.contains_iff_mem.mp edge
      exact (read b (rightSupported a b hit)).mpr (.inr ⟨a,hit,oneBit⟩)
    | along _ _ first next =>
      exact fun oneBit => next (first oneBit)
  have startsIn {a b : Nat} (path : Walk (edgesFromIncomingRows515 incoming) a b) : a ∈ scope := by
    induction path with
    | @step a b edge =>
      have hit : a ∈ incoming b := List.contains_iff_mem.mp edge
      exact supported b (rightSupported a b hit) a hit
    | along _ _ first _ => exact first
  constructor
  · exact sound (rank target) target rfl targetHere
  · rintro ⟨origin,same|walk,one⟩
    · subst origin
      exact (read target targetHere).mpr (.inl one)
    · exact propagate walk ((read origin (startsIn walk)).mpr (.inl one))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
