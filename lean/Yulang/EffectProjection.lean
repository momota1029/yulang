import Yulang.ConeWork
import Yulang.SccRegionRead

/-! Structural reachability only selects buckets of original tail IDs.
The requested row, never the representative, determines visible operations
and the transport and removal tests of each individual origin. -/
namespace Yulang.EffectProjection

open UnifiedInference.SccProjection
open UnifiedInference.SccProjection.Region
open UnifiedInference.AssociatedBounds.OutputShare (Frontier)

abbrev Tails := Nat → List Nat

/-- An address, not an expanded set, for each nonempty bucket in the cone.
Duplicated addresses, including through overlapping components, are allowed. -/
def Supports (t : Tails) (region keys : List Nat) : Prop :=
  ∀ i, i ∈ keys ↔ i ∈ region ∧ t i ≠ []

variable {g : Graph} {t : Tails} {root : Nat} {region keys : List Nat}

def active (t : Tails) (xs : List Nat) :=
  xs.filter fun i => !(t i).isEmpty

theorem supports_active (t : Tails) (xs : List Nat) : Supports t xs (active t xs) := by
  simp [Supports, active]

/-- Each merge can be represented by a pointer to either nonempty child
or a new pair. The empty and repeated child shortcuts preserve membership. -/
def union (a b : List Nat) : List Nat :=
  if a = [] then b else if b = [] ∨ a = b then a else a ++ b

theorem mem_union (a b : List Nat) (i : Nat) :
    i ∈ union a b ↔ i ∈ a ∨ i ∈ b := by
  unfold union
  split
  · next e => simp [e]
  · split
    · next e => rcases e with rfl | rfl <;> simp
    · exact List.mem_append

theorem Supports.merge {r s : List Nat} (a : Supports t region keys) (b : Supports t r s) :
    Supports t (region ++ r) (union keys s) := by
  intro i
  rw [mem_union, a i, b i, List.mem_append, or_and_right]

/-- In particular, ConeWork.component supplies this frontier for every
member of a mutually reachable component, with the same outgoing roots. -/
theorem reuse {fresh exits : List Nat} {saved : Nat → List Nat}
    (front : Frontier g root fresh exits) (ok : Bounded g) (inside : root < g.size)
    (cache : ∀ i ∈ exits, Supports t (visit g i) (saved i)) :
    Supports t (visit g root)
      (exits.foldr (fun i rest => union (saved i) rest) (active t fresh)) := by
  simp only [Supports, ← front.cover ok inside]
  clear front
  induction exits with
  | nil => simpa [Supports] using supports_active t fresh
  | cons i is ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp cache
    rw [List.flatMap_cons, List.append_assoc, List.foldr_cons]
    exact first.merge (ih rest)

/-- A newly present bucket requires invalidation only inside the region.
Adding an alias to an existing bucket keeps its address live. -/
theorem Supports.register (h : Supports t region keys) (bucket id : Nat)
    (safe : bucket ∈ region → t bucket ≠ []) :
    Supports (fun i => if i = bucket then t i ++ [id] else t i) region keys := by
  intro i
  rw [h i]
  by_cases e : i = bucket
  · subst i
    exact and_congr_right fun hi => by simp [safe hi]
  · simp [e]

def origins (t : Tails) (xs : List Nat) := compactIds (xs.flatMap t)

theorem Supports.origins_eq (h : Supports t region keys) :
    origins t keys = origins t region := by
  have l := compactIds_ordered (keys.flatMap t)
  have r := compactIds_ordered (region.flatMap t)
  apply List.Perm.eq_of_pairwise (fun x y _ _ a b => (Nat.lt_asymm a b).elim) l r
  apply (List.perm_ext_iff_of_nodup (l.imp Nat.ne_of_lt) (r.imp Nat.ne_of_lt)).mpr
  intro id
  simp only [compactIds_mem, List.mem_flatMap]
  exact exists_congr fun j => ⟨fun m => ⟨((h j).mp m.1).1, m.2⟩,
    fun m => ⟨(h j).mpr ⟨m.1, List.ne_nil_of_mem m.2⟩, m.2⟩⟩

/-- The summary is empty precisely when there is no reachable original
tail. Testing this condition does not inspect any callback plan. -/
theorem Supports.silent_iff (h : Supports t region keys) :
    keys = [] ↔ origins t region = [] := by
  rw [← h.origins_eq]
  constructor
  · intro eq
    subst keys
    exact List.eq_nil_iff_forall_not_mem.mpr fun j => by simp [origins, compactIds_mem]
  · intro no
    cases keys with
    | nil => rfl
    | cons i is =>
      have hit := ((h i).mp (.head _)).2
      obtain ⟨a, xs, eq⟩ := List.exists_cons_of_ne_nil hit
      have mem : a ∈ origins t (i :: is) :=
        (compactIds_mem ..).mpr (List.mem_flatMap.mpr ⟨i, .head _, eq ▸ List.mem_cons_self⟩)
      rw [no] at mem
      contradiction

/-- A reference projection, parameterized over operation payloads and
the entire end-to-end transport test (forwarded vs called, erased keys).
Normalization is the final sort and deduplication. -/
structure Reader (Op Plan Atom : Type) where
  visible : Nat → List Op
  emit : Op → Option Plan → Atom
  returned : Nat → Nat → Option Plan → Atom
  operationPlan : Nat → Op → Option Plan
  returnPlan : Nat → Nat → Option Plan
  normalize : List Atom → List Atom
  nil : normalize [] = []

namespace Reader

variable {Op Plan Atom : Type} (r : Reader Op Plan Atom)

def project (consumers : Bool) (row : Nat) (ids : List Nat) :=
  r.normalize (((r.visible row).map fun op =>
    r.emit op (if consumers then r.operationPlan row op else none)) ++
    (ids.map fun id => r.returned row id (if consumers then r.returnPlan row id else none)))

def direct (row : Nat) (ids : List Nat) :=
  r.normalize (((r.visible row).map fun op => r.emit op none) ++
    (ids.map fun id => r.returned row id none))

theorem visible_only (row : Nat) (emptyTails : ∀ i, t i = []) :
    r.project false row (origins t region) =
      r.normalize ((r.visible row).map fun op => r.emit op Option.none) := by
  have empty : Supports t region [] := by simp [Supports, emptyTails]
  rw [empty.silent_iff.mp rfl]
  simp [project]

theorem direct_exact (row : Nat) (h : Supports t region keys) :
    r.direct row (origins t keys) = r.project false row (origins t region) := by
  rw [h.origins_eq]
  rfl

theorem silent (consumers : Bool) (row : Nat) (h : Supports t region [])
    (invisible : r.visible row = []) :
    r.project consumers row (origins t region) = [] := by
  rw [h.silent_iff.mp rfl]
  simp [project, invisible, r.nil]

end Reader
end Yulang.EffectProjection
