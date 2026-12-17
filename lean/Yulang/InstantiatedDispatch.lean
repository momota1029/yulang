import Yulang.DispatchMap

/-!
# Dictionary selection after instantiation

The same generic expression may use different dictionaries at different
calls. A branch executed by the compiler sees the data of just that branch.
The type relevant to an occurrence can also depend on unused parameters.

* `Accepts` describes every output of an open dictionary and every
  producer reachable from the use in the original constraint graph.
* `FixedAt` is the specification for one application. Even a parameter
  that supplies no runtime value to this occurrence may widen its type.
* `prepare` shares the reverse edges and the four static observations.
  `apply` traverses only from the new contributions. `read_iff` proves the
  result at every port without a premise about execution order.
-/
namespace Yulang.UnifiedInference.InstantiatedDispatch

open SccProjection (Graph Bounded Path)
open SccProjection.Components (transpose)
open SccProjection.Broadcast (fromTranspose marks marked pops pop_bound)
open SccProjection.Region (Lower)
open AssociatedBounds DispatchRepresentation
open Fresh (Base)

variable {ι : Type}

/-- A list of bindings can contain multiple occurrences of a port.
All of them participate in the join. Absence means no extra contribution. -/
abbrev Bindings := List (Nat × Lower)
def At (xs : Bindings) (p : Nat) (t : Tag) : Prop :=
  ∃ v, (p, v) ∈ xs ∧ v.Has t

def bound (xs : Bindings) (p : Nat) : Lower :=
  xs.foldr (fun (j, v) rest => if p = j then v.join rest else rest) Lower.empty

theorem bound_iff (xs : Bindings) (p : Nat) (t : Tag) :
    (bound xs p).Has t ↔ At xs p t := by
  induction xs with
  | nil => simp [bound, At, Lower.has_empty]
  | cons a xs ih =>
    obtain ⟨j, v⟩ := a
    by_cases h : p = j
    · subst j
      simp [bound, Lower.has_join, At, or_and_right, exists_or] at ih ⊢
      exact or_congr_right ih
    · simpa [bound, At, h] using ih

def Accepts (q : Query ι) (xs : Bindings) (i : Nat) (ξ : ι → Base) (t : Tag) :=
  ∃ p, Path q.graph i p ∧ (((q.terms p).atChoice ξ).Has t ∨ At xs p t)

def FixedAt (q : Query ι) (xs : Bindings) (i : Nat) (b : Base) :=
  ∀ ξ, Admissible q.cap ξ → ∀ t, Accepts q xs i ξ t ↔ (atom b).Has t

def hit (xs : Bindings) (b : Base) (p : Nat) : Bool :=
  contains (bound xs p) b

def over (xs : Bindings) (b : Base) (p : Nat) : Bool :=
  exceeds (bound xs p) b

/-- Compile a type test into two independent searches. One witness can
come from the declaration or the actuals. Both sets must respect the cap. -/
theorem criterion (q : Query ι) (xs : Bindings) (i : Nat) (b : Base) :
    FixedAt q xs i b ↔
    (Reached (root q i) (minHit q.cap q.terms b) ∨ Reached (root q i) (hit xs b)) ∧
    ¬ Reached (root q i) (mayExceed q.cap q.terms b) ∧
    ¬ Reached (root q i) (over xs b) := by
  constructor
  · intro h
    have yes := (h _ (floor_admissible _) (.scalar (bit b))).mpr
      ((atom_contains _ _).mpr (Base.refl b))
    refine ⟨?_, (upper_iff ..).mpr ?_, ?_⟩
    · obtain ⟨p, path, e | e⟩ := yes
      · exact .inl ⟨p, path, e⟩
      · exact .inr ⟨p, path, (bound_iff ..).mpr e⟩
    · rintro ξ adm t ⟨p, path, e⟩
      exact (h ξ adm t).mp ⟨p, path, .inl e⟩
    · rintro ⟨p, path, e⟩
      have no : over xs b p = false := fits.mpr fun t ht =>
        (h _ (cap_admissible _) t).mp ⟨p, path, .inr ((bound_iff ..).mp ht)⟩
      simp [no] at e
  · rintro ⟨witness, ok, cap⟩ ξ adm t
    constructor
    · rintro ⟨p, path, e | e⟩
      · exact (upper_iff ..).mp ok ξ adm t ⟨p, path, e⟩
      · have no : over xs b p = false := Bool.eq_false_iff.mpr fun h => cap ⟨p, path, h⟩
        exact fits.mp no t ((bound_iff ..).mpr e)
    · intro mem
      rcases witness with ⟨p, path, e⟩ | ⟨p, path, e⟩
      · have low : Denotes (root q i) (floor ∘ q.cap) t := ⟨p, path, covers_atom e t mem⟩
        obtain ⟨p', path', e'⟩ := (extremes (q := root q i) adm t).1 low
        exact ⟨p', path', .inl e'⟩
      · exact ⟨p, path, .inr ((bound_iff ..).mp (covers_atom e t mem))⟩

/-- Read each binding once. The list definition of `bound` is only a
reference, never a search performed at each vertex of the graph. -/
def scatter (n : Nat) (xs : Bindings) : Array Lower :=
  xs.foldr (fun (i, v) a => a.modify i (v.join ·)) (Array.replicate n Lower.empty)

def Valid (n : Nat) (xs : Bindings) := ∀ x ∈ xs, x.1 < n

theorem scatter_eq {n : Nat} {xs : Bindings} (ok : Valid n xs) (p : Nat) :
    (scatter n xs)[p]? = if p < n then some (bound xs p) else none := by
  induction xs with
  | nil => simp [scatter, bound, Array.getElem?_replicate]
  | cons a xs ih =>
    obtain ⟨i,v⟩ := a
    have h : i < n := ok (i, v) (by simp)
    specialize ih (fun x mem => ok x (.tail _ mem))
    by_cases e : i = p
    · subst i
      simp [scatter, bound, h, Array.getElem?_modify] at ih ⊢
      exact ⟨_, ih, rfl⟩
    · simp [scatter, bound, e, Ne.symm e, Array.getElem?_modify] at ih ⊢
      exact ih

def seeds (n : Nat) (xs : Bindings) : Nat → Lower :=
  let saved := scatter n xs
  fun p => saved[p]?.getD Lower.empty

theorem seeds_eq {n : Nat} {xs : Bindings} (ok : Valid n xs) :
    seeds n xs = bound xs := by
  funext p
  unfold seeds
  rw [scatter_eq ok]
  split
  · rfl
  · next out =>
      show Lower.empty = _
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        obtain ⟨i,v⟩ := a
        have h : i < n := ok (i, v) (by simp)
        specialize ih (fun x mem => ok x (.tail _ mem))
        simp [bound, show p ≠ i by omega] at ih ⊢
        exact ih

structure Cache where
  rev : Graph
  base : Table

def prepare (q : Query ι) : Cache :=
  let rev := transpose q.graph
  ⟨rev, ⟨collect rev q .float, collect rev q .rat⟩⟩

def incoming (rev : Graph) (a : Nat → Lower) (b : Base) : Marks :=
  ⟨fromTranspose rev (fun p => contains (a p) b),
   fromTranspose rev (fun p => exceeds (a p) b)⟩

def apply (c : Cache) (xs : Bindings) : Table :=
  let a := seeds c.rev.size xs
  ⟨incoming c.rev a .float, incoming c.rev a .rat⟩

def merge (s d : Marks) (i : Nat) : Bool :=
  (s.hit[i]?.getD false || d.hit[i]?.getD false) &&
    !s.excluded[i]?.getD false && !d.excluded[i]?.getD false

def read (s d : Table) (i : Nat) : Option Base :=
  if merge s.float d.float i then some .float
  else if merge s.rat d.rat i then some .rat
  else none

theorem merge_iff (q : Query ι) {xs : Bindings} {i : Nat} (ok : Bounded q.graph)
    (hi : i < q.graph.size) (valid : Valid q.graph.size xs) (b : Base) :
    merge (collect (transpose q.graph) q b)
      (incoming (transpose q.graph) (seeds (transpose q.graph).size xs) b) i ↔
      FixedAt q xs i b := by
  have size : (transpose q.graph).size = q.graph.size := SccProjection.Components.size_scatter ..
  rw [size, seeds_eq valid, criterion]
  simp only [merge, collect, incoming, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, and_assoc]
  have good (f : Nat → Bool) := marked f ok hi
  unfold marks at good
  simp only [good]
  rfl

theorem exact_key {q : Query ι} {xs : Bindings} {i : Nat} {ξ : ι → Base}
    {a b : Base} (ok : Admissible q.cap ξ) (h : FixedAt q xs i b)
    (useTy : ∀ t, Accepts q xs i ξ t ↔ (atom a).Has t) : a = b := by
  have e := Lower.equal (normal_atom a) (normal_atom b)
    fun t => (useTy t).symm.trans (h ξ ok t)
  cases a <;> cases b <;> first | rfl | contradiction

def specialize (c : Cache) (xs : Bindings) : Nat → Option Base :=
  read c.base (apply c xs)

theorem read_iff (q : Query ι) {xs : Bindings} {i : Nat} (ok : Bounded q.graph)
    (hi : i < q.graph.size) (valid : Valid q.graph.size xs) (b : Base) :
    specialize (prepare q) xs i = some b ↔ Wider b ∧ FixedAt q xs i b := by
  simp only [specialize, read, prepare, apply]
  have same {a b : Base} (x : FixedAt q xs i a) (y : FixedAt q xs i b) : a = b :=
    exact_key (cap_admissible _) y (x _ (cap_admissible _))
  by_cases f : FixedAt q xs i .float
  · simp only [(merge_iff q ok hi valid _).mpr f, ↓reduceIte]
    exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .float ∧ FixedAt q xs i .float
      from ⟨.inl rfl, f⟩), fun h => congrArg some (same f h.2)⟩
  · simp only [mt (merge_iff q ok hi valid _).mp f]
    by_cases r : FixedAt q xs i .rat
    · simp only [(merge_iff q ok hi valid _).mpr r, ↓reduceIte]
      exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .rat ∧ FixedAt q xs i .rat
        from ⟨.inr rfl, r⟩), fun h => congrArg some (same r h.2)⟩
    · simp only [mt (merge_iff q ok hi valid _).mp r]
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl | rfl, h⟩
      · exact f h
      · exact r h

/-- The method, its output and its effects may all differ by key.
The original payload is converted exactly at this use. -/
theorem faithful {q : Query ι} {xs : Bindings} {i : Nat} {ξ : ι → Base}
    {b result : Base} {α β γ} (ok : Bounded q.graph)
    (hi : i < q.graph.size) (valid : Valid q.graph.size xs)
    (found : specialize (prepare q) xs i = some b) (legal : Admissible q.cap ξ)
    (ty : ∀ t, Accepts q xs i ξ t ↔ (atom result).Has t)
    {x : Item α} (actual : Accepts q xs i ξ (.scalar (bit x.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b x) ∧
    use convert dispatch (attach b x) = dispatch result (convert result x) := by
  have key := ((read_iff q ok hi valid b).mp found).2
  rw [exact_key legal key ty]
  exact ⟨(atom_contains _ _).mp ((key _ legal _).mp actual), rfl⟩

/-- Work counted in stack pops. The transpose and static four passes are
constructed once. Reading a new environment additionally visits each
binding once (`scatter`), and each expression requests two bit tests. -/
def visits (g : Graph) (xs : Bindings) (b : Base) :=
  pops g (hit xs b) + pops g (over xs b)

theorem work {g : Graph} (ok : Bounded g) (xs : Bindings) :
    visits g xs .float + visits g xs .rat ≤ 4 * (g.size + SccProjection.Local.arcCount g + 1) := by
  unfold visits
  have u := pop_bound (hit xs .float) ok
  have v := pop_bound (over xs .float) ok
  have w := pop_bound (hit xs .rat) ok
  have x := pop_bound (over xs .rat) ok
  omega

end Yulang.UnifiedInference.InstantiatedDispatch
