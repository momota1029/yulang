import Yulang.InstantiatedDispatch

/-!
# One scalar dictionary across all requests in a group (§6.3)

Each request has its own receiver expression and still evaluates its own
payload. The shared role imposes the union of their inputs. No single site
need already denote this union. Read the two *independent* bits at every
site: at least one guaranteed hit and no possible excess in the entire group.

The group is supplied by role sharing. These statements quantify over all
groups in the original graph, all substitutions, and all scalar bindings.
The mapping from syntax to those vertices and all argument conversions
remain separate implementation obligations.
-/
namespace Yulang.UnifiedInference.GroupedDispatch

open SccProjection (Bounded Path)
open SccProjection.Components (transpose)
open SccProjection.Broadcast (fromTranspose marks marked)
open AssociatedBounds DispatchRepresentation
open InstantiatedDispatch (Bindings Accepts bound bound_iff hit over Valid seeds seeds_eq
  prepare incoming)
open Fresh (Base)

variable {ι : Type} {q : Query ι} {xs : Bindings} {group : List Nat}

def Meaning (q : Query ι) (xs : Bindings) (group : List Nat)
    (ξ : ι → Base) (t : Tag) :=
  ∃ i ∈ group, Accepts q xs i ξ t

def FixedAt (q : Query ι) (xs : Bindings) (group : List Nat) (b : Base) :=
  ∀ ξ, Admissible q.cap ξ → ∀ t, Meaning q xs group ξ t ↔ (atom b).Has t

def Hit (q : Query ι) (xs : Bindings) (b : Base) (i : Nat) :=
  Reached (root q i) (minHit q.cap q.terms b) ∨ Reached (root q i) (hit xs b)

def Excluded (q : Query ι) (xs : Bindings) (b : Base) (i : Nat) :=
  Reached (root q i) (mayExceed q.cap q.terms b) ∨ Reached (root q i) (over xs b)

/-- A witness can come from either the definition or an actual. Every
other site must still be bounded by the same key. -/
theorem criterion (q : Query ι) (xs : Bindings) (group : List Nat) (b : Base) :
    FixedAt q xs group b ↔
    (∃ i ∈ group, Hit q xs b i) ∧ ¬ ∃ i ∈ group, Excluded q xs b i := by
  constructor
  · intro h
    obtain ⟨i, mem, p, path, contributes⟩ :=
      (h _ (floor_admissible _) (.scalar (bit b))).mpr
        ((atom_contains _ _).mpr (Base.refl b))
    constructor
    · refine ⟨i, mem, ?_⟩
      rcases contributes with e | e
      · exact .inl ⟨p, path, e⟩
      · exact .inr ⟨p, path, (bound_iff ..).mpr e⟩
    · rintro ⟨j, m, bad | ⟨k, step, bad⟩⟩
      · exact (upper_iff (root q j) b).mpr (fun ξ adm t ⟨k, step, e⟩ =>
          (h ξ adm t).mp ⟨j, m, k, step, .inl e⟩) bad
      · have no : over xs b k = false := fits.mpr fun t ht =>
          (h _ (cap_admissible _) t).mp ⟨j, m, k, step, .inr ((bound_iff ..).mp ht)⟩
        simp [no] at bad
  · rintro ⟨⟨i, mem, witness⟩, safe⟩ ξ adm t
    constructor
    · rintro ⟨j, m, p, path, e | e⟩
      · exact (upper_iff ..).mp (fun bad => safe ⟨j, m, .inl bad⟩) ξ adm t ⟨p, path, e⟩
      · have no : over xs b p = false :=
          Bool.eq_false_iff.mpr fun h => safe ⟨j, m, .inr ⟨p, path, h⟩⟩
        exact fits.mp no t ((bound_iff ..).mpr e)
    · intro ht
      refine ⟨i, mem, ?_⟩
      rcases witness with ⟨p, path, e⟩ | ⟨p, path, e⟩
      · have low : Denotes (root q i) (floor ∘ q.cap) t := ⟨p, path, covers_atom e t ht⟩
        obtain ⟨k, step, h⟩ := (extremes (q := root q i) adm t).1 low
        exact ⟨k, step, .inl h⟩
      · exact ⟨p, path, .inr ((bound_iff ..).mp (covers_atom e t ht))⟩

def test (s d : Marks) (group : List Nat) : Bool :=
  (group.any fun i => s.hit[i]?.getD false || d.hit[i]?.getD false) &&
  !(group.any fun i => s.excluded[i]?.getD false || d.excluded[i]?.getD false)

def Inside (q : Query ι) (group : List Nat) := ∀ i ∈ group, i < q.graph.size

theorem test_iff (ok : Bounded q.graph) (inside : Inside q group)
    (valid : Valid q.graph.size xs) (b : Base) :
    test (collect (transpose q.graph) q b)
      (incoming (transpose q.graph) (seeds (transpose q.graph).size xs) b) group ↔
      FixedAt q xs group b := by
  have size : (transpose q.graph).size = q.graph.size :=
    SccProjection.Components.size_scatter ..
  rw [size, seeds_eq valid, criterion]
  simp only [test, collect, incoming, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.any_eq_true, Bool.or_eq_true]
  have bits (f : Nat → Bool) (i : Nat) (m : i ∈ group) := marked f ok (inside i m)
  unfold marks at bits
  refine and_congr ?_ (not_congr ?_)
  · exact exists_congr fun i => and_congr_right fun m => by
      simp only [bits _ i m]; rfl
  · exact exists_congr fun i => and_congr_right fun m => by
      simp only [bits _ i m]; rfl

def read (s d : Table) (group : List Nat) : Option Base :=
  if test s.float d.float group then some .float
  else if test s.rat d.rat group then some .rat
  else none

def specialize (q : Query ι) (xs : Bindings) : List Nat → Option Base :=
  read (prepare q).base (InstantiatedDispatch.apply (prepare q) xs)

theorem exact_key {ξ : ι → Base} {a b : Base}
    (ok : Admissible q.cap ξ) (h : FixedAt q xs group b)
    (useTy : ∀ t, Meaning q xs group ξ t ↔ (atom a).Has t) : a = b := by
  have eq := SccProjection.Region.Lower.equal (normal_atom a) (normal_atom b)
    fun t => (useTy t).symm.trans (h ξ ok t)
  cases a <;> cases b <;> first | rfl | contradiction

theorem read_iff (ok : Bounded q.graph) (inside : Inside q group)
    (valid : Valid q.graph.size xs) (b : Base) :
    specialize q xs group = some b ↔ Wider b ∧ FixedAt q xs group b := by
  simp only [specialize, read, prepare, InstantiatedDispatch.apply]
  have same {u v : Base} (x : FixedAt q xs group u) (y : FixedAt q xs group v) : u = v :=
    exact_key (cap_admissible _) y (x _ (cap_admissible _))
  by_cases f : FixedAt q xs group .float
  · simp only [(test_iff ok inside valid _).mpr f, ↓reduceIte]
    exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .float ∧ FixedAt q xs group .float
      from ⟨.inl rfl, f⟩), fun h => congrArg some (same f h.2)⟩
  · simp only [mt (test_iff ok inside valid _).mp f]
    by_cases r : FixedAt q xs group .rat
    · simp only [(test_iff ok inside valid _).mpr r, ↓reduceIte]
      exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .rat ∧ FixedAt q xs group .rat
        from ⟨.inr rfl, r⟩), fun h => congrArg some (same r h.2)⟩
    · simp only [mt (test_iff ok inside valid _).mp r]
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl | rfl, h⟩
      · exact f h
      · exact r h

/-- Every site selects the same dictionary, even if its own payload
comes from a strictly smaller numeric type than another receiver. -/
theorem faithful {ξ : ι → Base} {b result : Base} {α β γ} {i : Nat}
    (ok : Bounded q.graph) (inside : Inside q group) (valid : Valid q.graph.size xs)
    (found : specialize q xs group = some b) (legal : Admissible q.cap ξ)
    (ty : ∀ t, Meaning q xs group ξ t ↔ (atom result).Has t)
    (mem : i ∈ group) {x : Item α} (actual : Accepts q xs i ξ (.scalar (bit x.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b x) ∧
    use convert dispatch (attach b x) = dispatch result (convert result x) := by
  have key := ((read_iff ok inside valid b).mp found).2
  rw [exact_key legal key ty]
  exact ⟨(atom_contains _ _).mp ((key _ legal _).mp ⟨i, mem, actual⟩), rfl⟩

/-- Two scans per candidate (hit and exclusion), two candidate keys.
Short-circuiting can only reduce these source visits. No search of the
predecessor graph is repeated for an individual method occurrence. -/
def scans (groups : List (List Nat)) : Nat := (groups.map (fun g => 4 * g.length)).sum

theorem work (ok : Bounded q.graph) (xs : Bindings) (groups : List (List Nat)) :
    InstantiatedDispatch.visits q.graph xs .float +
    InstantiatedDispatch.visits q.graph xs .rat + scans groups ≤
      4 * (q.graph.size + SccProjection.Local.arcCount q.graph + 1 + groups.flatten.length) := by
  have sum : scans groups = 4 * groups.flatten.length := by
    induction groups with
    | nil => simp [scans]
    | cons g gs ih =>
      simp only [scans, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        Nat.mul_add] at ih ⊢
      rw [ih]
  rw [sum]
  have calls := InstantiatedDispatch.work ok xs
  omega

end Yulang.UnifiedInference.GroupedDispatch
