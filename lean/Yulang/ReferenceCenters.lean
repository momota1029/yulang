import Yulang.SequenceBounds

/-!
# Sequence contents of an established reference (§4.6, §4b.1, §6.5)

A callback may accept a supertype of the value read from a cell and
return a subtype of what can be stored there. Reusing a reference through
a claimed type must preserve every callback contract of the claim. The
identity callback alone detects every disagreement of the two centers.

We consider established heads, their type arguments and the two type
positions of the callback. An application can use any fixed surrounding
positive frames from SequenceBounds. Effects, liveness, changes of
representation while building a fresh literal, and the implementation
of a particular run field are separate questions.
-/
namespace Yulang.ReferenceCenters
open SequenceBounds ArrayVariance
open CommonNominalCarrier (Equivalent subtype_refl subtype_trans)
open CommonNominalEmbedding (embed)

variable (name : Nat) (fs : List Frame)
variable {x y z : Source}

def flows (x y : Source) := Whole name fs x y.1 y.2

theorem refl (x : Source) : flows name fs x x := by
  rw [flows, whole_iff]
  exact ⟨by simp [allows], subtype_refl _, subtype_refl _⟩

theorem trans (xy : flows name fs x y) (yz : flows name fs y z) : flows name fs x z := by
  simp only [flows, whole_iff, allows, decide_eq_true_eq] at *
  refine ⟨?_, subtype_trans xy.2.1 yz.2.1, subtype_trans yz.2.2 xy.2.2⟩
  rcases yz.1 with e | e
  · rw [← e]
    exact xy.1
  · exact .inr e

def callback (center input output : Source) :=
  flows name fs center input ∧ flows name fs output center

def permitsRun (actual claim : Source) :=
  ∀ a b, callback name fs claim a b → callback name fs actual a b

theorem identity_iff (actual claim : Source) :
    permitsRun name fs actual claim ↔ callback name fs actual claim claim := by
  constructor
  · exact fun h => h _ _ ⟨refl _ _ _, refl _ _ _⟩
  · exact fun h _ _ f => ⟨trans _ _ h.1 f.1, trans _ _ f.2 h.2⟩

theorem exact_iff (actual claim : Source) :
    permitsRun name fs actual claim ↔
      actual.1 = claim.1 ∧ Equivalent actual.2 claim.2 := by
  rw [identity_iff]
  simp only [callback, flows, whole_iff, allows, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, eq⟩, h', _⟩
    exact ⟨by grind, eq⟩
  · exact fun ⟨k, eq⟩ => ⟨⟨.inl k, eq⟩, .inl k.symm, eq.2, eq.1⟩

/-- A selection may take either branch, even if a particular run never
invokes its callback. Keeping the first source as center is complete. -/
theorem alternatives_iff (first : Source) (rest : List Source) :
    (∃ t, ∀ s ∈ first :: rest, permitsRun name fs s t) ↔
      ∀ s ∈ rest, s.1 = first.1 ∧ Equivalent s.2 first.2 := by
  simp only [List.forall_mem_cons, exact_iff]
  constructor
  · rintro ⟨t, ⟨head, p⟩, h⟩ s mem
    obtain ⟨same, q⟩ := h s mem
    exact ⟨same.trans head.symm, subtype_trans q.1 p.2, subtype_trans p.1 q.2⟩
  · exact fun h => ⟨first, ⟨rfl, subtype_refl _, subtype_refl _⟩, h⟩

theorem one_way (t : CommonNominalCarrier.Ty) :
    flows name fs (.array, t) (.list, t) ∧
    ¬permitsRun name fs (.array, t) (.list, t) := by
  rw [flows, whole_iff, exact_iff]
  exact ⟨⟨rfl, subtype_refl _, subtype_refl _⟩, fun h => by cases h.1⟩

theorem widths (s t : Kind) (xs ys : List Common.Ty) (hne : xs.length ≠ ys.length) :
    ¬permitsRun name fs (productSource s xs) (productSource t ys) := by
  intro h
  exact (different_arities name fs s t xs ys hne).1
    ((fixed_pair_iff ..).mpr ((exact_iff ..).mp h).2)

def nested (k : Kind) (family : Kind → Nat) (inner : Source) : Source :=
  (k, seq (family inner.1) inner.2)

theorem nested_iff (s t : Kind) (family : Kind → Nat) (inj : Function.Injective family)
    (a b : Source) :
    permitsRun name fs (nested s family a) (nested t family b) ↔
      s = t ∧ permitsRun name fs a b := by
  simp only [exact_iff, nested]
  constructor
  · rintro ⟨out, h, _⟩
    have he := ((CommonNominalCarrier.nominal_regular_invariant_exact ..).mp h).1
    have head := inj he
    rw [head, seq_iff] at h
    exact ⟨out, head, h⟩
  · rintro ⟨out, head, h⟩
    rw [head]
    exact ⟨out, (seq_iff ..).mpr h, (seq_iff ..).mpr ⟨h.2, h.1⟩⟩

namespace Replay

def check (s t : Kind) (a b : Inference.Base) : Bool := decide (s = t ∧ a = b)

theorem check_iff (s t : Kind) (a b : Inference.Base) :
    check s t a b = true ↔ permitsRun name fs (s, embed (.base a)) (t, embed (.base b)) := by
  simp only [check, decide_eq_true_eq, exact_iff]
  rw [← fixed_bases_iff name fs s t a b, fixed_pair_iff]

end Replay
end Yulang.ReferenceCenters
