import Yulang.DispatchRepresentation
import Yulang.SccBroadcast

/-! A read per site would walk a long shared prefix repeatedly. Reverse
the graph once instead, and propagate four bits for the two nontrivial
numeric widenings. An empty seed set needs no propagation. -/
namespace Yulang.UnifiedInference.DispatchRepresentation

open SccProjection (Graph Bounded)
open SccProjection.Components (transpose)
open SccProjection.Broadcast (fromTranspose marks marked pops pop_bound)
open AssociatedBounds (Query Fixed)
open Fresh (Base)

variable {ι : Type}

structure Marks where
  hit : Array Bool
  excluded : Array Bool

def Marks.atPort (m : Marks) (i : Nat) :=
  m.hit[i]?.getD false && !m.excluded[i]?.getD false

def collect (rev : Graph) (q : Query ι) (b : Base) : Marks :=
  ⟨fromTranspose rev (minHit q.cap q.terms b), fromTranspose rev (mayExceed q.cap q.terms b)⟩

def root (q : Query ι) (i : Nat) : Query ι := {q with start := i}

theorem correct (q : Query ι) {i : Nat} (ok : Bounded q.graph)
    (hi : i < q.graph.size) (b : Base) :
    (collect (transpose q.graph) q b).atPort i ↔ Fixed (root q i) b := by
  rw [← forced_iff, Marks.atPort, Bool.and_eq_true, Bool.not_eq_true']
  change ((marks q.graph _)[i]?.getD false = true ∧
      (marks q.graph _)[i]?.getD false = false) ↔ _
  rw [marked _ ok hi, ← Bool.not_eq_true, marked _ ok hi]
  rfl

structure Table where
  float : Marks
  rat : Marks

def build (q : Query ι) : Table :=
  let rev := transpose q.graph
  ⟨collect rev q .float, collect rev q .rat⟩

def Table.get (t : Table) (i : Nat) : Option Base :=
  if t.float.atPort i then some .float
  else if t.rat.atPort i then some .rat
  else none

def Wider (b : Base) : Prop := b = .float ∨ b = .rat

theorem unique_target {q : Query ι} {a b : Base} (ha : Fixed q a) (hb : Fixed q b) :
    a = b :=
  AssociatedBounds.unique (AssociatedBounds.cap_admissible _) hb (ha _ (AssociatedBounds.cap_admissible _))

theorem get_iff (q : Query ι) {i : Nat} (ok : Bounded q.graph)
    (hi : i < q.graph.size) (b : Base) :
    (build q).get i = some b ↔ Wider b ∧ Fixed (root q i) b := by
  simp only [build, Table.get]
  by_cases wide : (collect (transpose q.graph) q .float).atPort i = true
  · simp only [wide, ↓reduceIte]
    have h := (correct q ok hi .float).mp wide
    exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .float ∧ Fixed (root q i) .float from
      ⟨.inl rfl, h⟩), fun claim => congrArg some (unique_target h claim.2)⟩
  · simp only [wide]
    by_cases exactRat : (collect (transpose q.graph) q .rat).atPort i = true
    · simp only [exactRat, ↓reduceIte]
      have h := (correct q ok hi .rat).mp exactRat
      exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .rat ∧ Fixed (root q i) .rat from
        ⟨.inr rfl, h⟩), fun claim => congrArg some (unique_target h claim.2)⟩
    · simp only [exactRat]
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl | rfl, h⟩
      · exact wide ((correct q ok hi _).mpr h)
      · exact exactRat ((correct q ok hi _).mpr h)

def visits (q : Query ι) (b : Base) :=
  pops q.graph (minHit q.cap q.terms b) + pops q.graph (mayExceed q.cap q.terms b)

theorem work (q : Query ι) (ok : Bounded q.graph) :
    visits q .float + visits q .rat ≤
      4 * (q.graph.size + SccProjection.Local.arcCount q.graph + 1) := by
  have each (b : Base) : visits q b ≤
      2 * (q.graph.size + SccProjection.Local.arcCount q.graph + 1) := by
    unfold visits
    rw [Nat.two_mul]
    exact Nat.add_le_add (pop_bound _ ok) (pop_bound _ ok)
  have f := each .float
  have r := each .rat
  omega

/-- End-to-end at a fixed scalar use. `dispatch` may choose a body
with its own associated type and latent row. -/
theorem faithful {q : Query ι} {i : Nat} {b result : Base} {ξ : ι → Base} {α β γ}
    (ok : Bounded q.graph) (hi : i < q.graph.size) (found : (build q).get i = some b)
    (legal : AssociatedBounds.Admissible q.cap ξ)
    (ty : ∀ t, AssociatedBounds.Denotes (root q i) ξ t ↔ (AssociatedBounds.atom result).Has t)
    {x : Item α} (actual : IsValue (root q i) ξ x)
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b x) ∧
    use convert dispatch (attach b x) = dispatch result (convert result x) :=
  specializes ((get_iff q ok hi b).mp found).2 legal ty actual convert dispatch

end Yulang.UnifiedInference.DispatchRepresentation
