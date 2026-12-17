import Yulang.PendingOutputs

/-!
# Keys at a join (§3b.3, §6.3, §6.5)

A dictionary is selected by the inferred type of an occurrence. A
specialized branch can return an integer even though its type at the
use is `float`. Looking up the integer dictionary would change both the
associated type and the row. The payload is still printed as supplied.
Only a use demanding a representation needs a conversion.

First give two tests on producers independent of any execution path.
The first finds a witness for the type at the least admissible assignment.
The second excludes every producer that can violate the upper bound.
`forced_iff` characterizes the full universal type judgment, including
the case of a varying child projection.
-/
namespace Yulang.UnifiedInference.DispatchRepresentation

open AssociatedBounds
open SccProjection (Path)
open SccProjection.Region (Lower)
open Fresh (Base)

def bit : Base → Nat
  | .int => 0 | .bool => 1 | .str => 2 | .rat => 3 | .float => 4

def contains (v : Lower) (b : Base) : Bool :=
  (Lower.downward v.scalars).getLsbD (bit b)

theorem at_bit (v : Lower) (b : Base) : contains v b ↔ v.Has (.scalar (bit b)) := Iff.rfl

theorem atom_contains (x b : Base) : contains (atom b) x ↔ x.below b := by
  cases x <;> cases b <;> decide

/-- The three numeric bits form the chain `int ≤ rat ≤ float`. -/
private theorem absorbed :
    ∀ x : BitVec 8, ∀ b : Base,
    (Lower.downward x).getLsbD (bit b) = true →
    Lower.canonical ((atom b).scalars ||| x) = Lower.canonical x := by
  intro x b
  cases b <;> revert x <;> decide +kernel

theorem covers_atom {v : Lower} {b : Base} (yes : contains v b) (t : Tag)
    (inBase : (atom b).Has t) : v.Has t := by
  have e : (atom b).join v = v.join Lower.empty := by
    obtain ⟨bits, unit, ran⟩ := v
    have h := absorbed bits b yes
    have hz : (atom b).unit = false ∧ (atom b).range = false := by cases b <;> decide
    simp [Lower.join, Lower.empty, h, hz.1, hz.2]
  have mem := (Lower.has_join (atom b) v t).mpr (.inl inBase)
  rw [e, Lower.has_join] at mem
  exact mem.resolve_right (Lower.has_empty t)

def exceeds (v : Lower) (b : Base) : Bool :=
  !decide (v.join (atom b) = atom b)

theorem fits {v : Lower} {b : Base} :
    exceeds v b = false ↔ ∀ t, v.Has t → (atom b).Has t := by
  simp [exceeds]
  constructor
  · intro e t mem
    have h := (Lower.has_join v (atom b) t).mpr (.inl mem)
    rwa [e] at h
  · intro sub
    apply Lower.equal (Lower.normal_join ..) (normal_atom b)
    intro t
    rw [Lower.has_join]
    exact ⟨fun p => p.elim (sub t) id, Or.inr⟩

variable {ι : Type}

def minHit (cap : ι → Base) (source : Nat → Source ι) (b : Base) (i : Nat) : Bool :=
  contains ((source i).atChoice (floor ∘ cap)) b

def mayExceed (cap : ι → Base) (source : Nat → Source ι) (b : Base) (i : Nat) : Bool :=
  exceeds ((source i).atChoice cap) b

def Reached (q : Query ι) (seed : Nat → Bool) := ∃ i, Path q.graph q.start i ∧ seed i

def Forced (q : Query ι) (b : Base) : Prop :=
  Reached q (minHit q.cap q.terms b) ∧ ¬ Reached q (mayExceed q.cap q.terms b)

theorem upper_iff (q : Query ι) (b : Base) :
    ¬ Reached q (mayExceed q.cap q.terms b) ↔ Capped q b := by
  rw [covariant_iff]
  constructor
  · rintro no t ⟨i, p, v⟩
    have absent : mayExceed q.cap q.terms b i = false :=
      Bool.eq_false_iff.mpr (fun e => no ⟨i, p, e⟩)
    exact fits.mp absent t v
  · rintro below ⟨i,p,hit⟩
    have miss : mayExceed q.cap q.terms b i = false :=
      fits.mpr fun t v => below t ⟨i,p,v⟩
    simp [miss] at hit

theorem forced_iff (q : Query ι) (b : Base) : Forced q b ↔ Fixed q b := by
  rw [Forced, upper_iff]
  constructor
  · rintro ⟨⟨i, p, has⟩, cap⟩ ξ ok t
    exact ⟨cap ξ ok t, fun h => (extremes ok t).1 ⟨i, p, covers_atom has t h⟩⟩
  · intro h
    refine ⟨?_, fun ξ ok t => (h ξ ok t).mp⟩
    exact (h _ (floor_admissible _) (.scalar (bit b))).mpr ((atom_contains b b).mpr (Base.refl _))

/-- Actual data can be narrower than its public key. A proof of
exactness attaches a key to that data without changing it. In
particular, replacing the chosen branch by any other well-typed branch
leaves the role, its output type, and its effects unchanged. -/
structure Item (α : Type) where
  data : α
  kind : Base

structure Plan (α : Type) where
  item : Item α
  key : Base

def attach {α} (b : Base) (v : Item α) : Plan α := ⟨v, b⟩

def Safe {α} (x : Plan α) : Prop := x.item.kind.below x.key

def IsValue {α} (q : Query ι) (ξ : ι → Base) (x : Item α) :=
  Denotes q ξ (.scalar (bit x.kind))

theorem safe {α} {q : Query ι} {ξ : ι → Base} {b : Base} {x : Item α}
    (fixed : Fixed q b) (admit : Admissible q.cap ξ) (actual : IsValue q ξ x) :
    Safe (attach b x) :=
  (atom_contains x.kind b).mp ((fixed ξ admit _).mp actual)

theorem exact_key {α β} {q : Query ι} {ξ : ι → Base} {b result : Base}
    (fixed : Fixed q b) (admit : Admissible q.cap ξ)
    (ty : ∀ t, Denotes q ξ t ↔ (atom result).Has t)
    (x : Item α) (lookup : Base → β) :
    lookup (attach b x).key = lookup result ∧ (attach b x).item = x :=
  ⟨(congrArg lookup (unique admit fixed ty)).symm, rfl⟩

/-- The representation conversion runs at the use, on the selected
value only. No operation or representation is assumed pure. -/
def use {α β γ} (convert : Base → Item α → β) (dispatch : Base → β → γ) (x : Plan α) :=
  dispatch x.key (convert x.key x.item)

theorem specializes {α β γ} {q : Query ι} {ξ : ι → Base} {b result : Base}
    (fixed : Fixed q b) (admit : Admissible q.cap ξ)
    (ty : ∀ t, Denotes q ξ t ↔ (atom result).Has t)
    {x : Item α} (actual : IsValue q ξ x)
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b x) ∧
    use convert dispatch (attach b x) = dispatch result (convert result x) := by
  rw [unique admit fixed ty]
  exact ⟨safe fixed admit actual, rfl⟩

end Yulang.UnifiedInference.DispatchRepresentation
