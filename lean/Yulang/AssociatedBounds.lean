import Fresh.Primitive
import Yulang.SccScalarBound
import Yulang.SccRegion

/-!
# Associated scalar outputs in an open implementation (§6.3)

`Fixed` and `Capped` quantify over **all** choices of child dictionaries'
scalar outputs subject to the public bounds. A class may occur more than
once and has just one output per assignment. A known upper bound suffices to
check a covariant use. It need not identify a dictionary or prove equality.

`universal_iff` and `covariant_iff` reduce the judgments to extremal inputs.
`OutputScan` connects them to one visit of the predecessors. A source
graph contains just the scalar producers and value inclusions visible at a
selection site. Construction of that graph is a separate obligation.
-/
namespace Yulang.UnifiedInference.AssociatedBounds

open Fresh (Base)
open SccProjection (Graph Path Bounded)
open SccProjection.Region (Lower)

abbrev Tag := Lower.Tag

/-- An ordinary port contributes the local bound, which may be a union or
empty. A premise slot stands for a scalar in a shared class. The class is
formed *after* meeting simultaneous constraints on the same output. -/
inductive Source (ι : Type) where
  | fixed (bound : Lower)
  | child (id : ι)
  deriving Repr

/-- The numeric tag positions follow `interval::Base` in yu-core. -/
def atom : Base → Lower
  | .int   => ⟨1, false, false⟩
  | .bool  => ⟨2, false, false⟩
  | .str   => ⟨4, false, false⟩
  | .rat   => ⟨8, false, false⟩
  | .float => ⟨16, false, false⟩

variable {ι : Type}

def Source.atChoice (ξ : ι → Base) : Source ι → Lower
  | .fixed b => b
  | .child j => atom (ξ j)

def Admissible (cap ξ : ι → Base) : Prop := ∀ j, (ξ j).below (cap j)

structure Query (ι : Type) where
  graph : Graph
  start : Nat
  terms : Nat → Source ι
  cap : ι → Base

/-- What a particular assignment contributes, independent of traversal,
duplicates, and the representation of the accumulated union. -/
def Denotes (q : Query ι) (ξ : ι → Base) (t : Tag) :=
  ∃ i, Path q.graph q.start i ∧ ((q.terms i).atChoice ξ).Has t

/-- Exact scalar evidence, suitable for choosing an implementation. -/
def Fixed (q : Query ι) (b : Base) :=
  ∀ ξ, Admissible q.cap ξ → ∀ t, Denotes q ξ t ↔ (atom b).Has t

/-- A covariant use needs only this direction of the implication. -/
def Capped (q : Query ι) (b : Base) :=
  ∀ ξ, Admissible q.cap ξ → ∀ t, Denotes q ξ t → (atom b).Has t

/-- A witness of the least possible *scalar*, not a lower bound of
`never`. The evidence check at the caller requires an actual base type. -/
def floor : Base → Base
  | .rat | .float => .int
  | b => b

theorem floor_le {x b : Base} (h : x.below b) : (floor b).below x := by
  cases b <;> cases x <;> first | rfl | contradiction

theorem floor_admissible (cap : ι → Base) : Admissible cap (floor ∘ cap) := by
  intro i
  exact floor_le (Base.refl (cap i))

theorem cap_admissible (cap : ι → Base) : Admissible cap cap := fun _ => Base.refl _

theorem normal_atom (b : Base) : (atom b).Normal := by cases b <;> rfl

theorem atom_join {a b : Base} (h : a.below b) :
    (atom a).join (atom b) = atom b := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem atom_mono {a b : Base} (h : a.below b) (t : Tag) :
    (atom a).Has t → (atom b).Has t := by
  intro ha
  have h' := (Lower.has_join (atom a) (atom b) t).mpr (.inl ha)
  rwa [atom_join h] at h'

theorem mono (q : Query ι) {ξ ζ : ι → Base} (h : Admissible ζ ξ) (t : Tag) :
    Denotes q ξ t → Denotes q ζ t := by
  rintro ⟨i, path, mem⟩
  refine ⟨i, path, ?_⟩
  cases e : q.terms i with
  | fixed b => rw [e] at mem; exact mem
  | child j => rw [e] at mem; exact atom_mono (h j) t mem

theorem extremes {q : Query ι} {ξ : ι → Base} (ok : Admissible q.cap ξ) (t : Tag) :
    (Denotes q (floor ∘ q.cap) t → Denotes q ξ t) ∧
    (Denotes q ξ t → Denotes q q.cap t) :=
  ⟨mono q (fun j => floor_le (ok j)) t, mono q ok t⟩

/-- At a fixed use site, a row lookup on the selected key gives the
same result for every admitted substitution. No property of the
dictionaries themselves, or equality of their effects, is assumed. -/
theorem unique {q : Query ι} {a b : Base} {ξ : ι → Base}
    (ok : Admissible q.cap ξ) (fixed : Fixed q b)
    (actual : ∀ t, Denotes q ξ t ↔ (atom a).Has t) : a = b := by
  have equal := Lower.equal (normal_atom a) (normal_atom b) fun t =>
    (actual t).symm.trans (fixed ξ ok t)
  cases a <;> cases b <;> first | rfl | contradiction

/-- Selecting any row, value projection or body by this key commutes
with specialization. The result can be a higher-order value. -/
theorem select {q : Query ι} {a b : Base} {ξ : ι → Base} {β : Type} (lookup : Base → β)
    (ok : Admissible q.cap ξ) (fixed : Fixed q b)
    (actual : ∀ t, Denotes q ξ t ↔ (atom a).Has t) : lookup a = lookup b :=
  congrArg lookup (unique ok fixed actual)

/-- These equalities are declarative. In particular one does not have
to posit that the output the engine happened to find is the least one. -/
theorem universal_iff (q : Query ι) (b : Base) :
    Fixed q b ↔
      (∀ t, Denotes q (floor ∘ q.cap) t ↔ (atom b).Has t) ∧
      (∀ t, Denotes q q.cap t ↔ (atom b).Has t) := by
  refine ⟨fun h => ⟨h _ (floor_admissible _), h _ (cap_admissible _)⟩, ?_⟩
  rintro ⟨lo, hi⟩ ξ ok t
  exact ⟨fun h => (hi t).mp ((extremes ok t).2 h),
    fun h => (extremes ok t).1 ((lo t).mpr h)⟩

theorem covariant_iff (q : Query ι) (b : Base) :
    Capped q b ↔ ∀ t, Denotes q q.cap t → (atom b).Has t :=
  ⟨fun h => h _ (cap_admissible _), fun h _ ok t hit => h t ((extremes ok t).2 hit)⟩

/-- A proof of ambiguity provides two admitted assignments, not just
a failed attempt to establish equality. -/
theorem separates (q : Query ι) :
    (∃ ξ ζ t, Admissible q.cap ξ ∧ Admissible q.cap ζ ∧
      Denotes q ξ t ∧ ¬Denotes q ζ t) ↔
    ∃ t, Denotes q q.cap t ∧ ¬Denotes q (floor ∘ q.cap) t := by
  constructor
  · rintro ⟨ξ, ζ, t, x, z, hx, hz⟩
    exact ⟨t, (extremes x t).2 hx, fun h => hz ((extremes z t).1 h)⟩
  · rintro ⟨t, h, k⟩
    exact ⟨_, _, t, cap_admissible _, floor_admissible _, h, k⟩

end Yulang.UnifiedInference.AssociatedBounds
