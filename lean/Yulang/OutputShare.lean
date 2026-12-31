import Yulang.RustOutput

/-!
# Reusing overlapping predecessor regions in a fixed selection wave

Each cached root describes a whole predecessor cone. A new read may
stop there and join its summary with those of other roots and the new
vertices. The cones may overlap each other or the new vertices, including
on cycles. All summaries must describe the same graph, scalar alternatives,
pending predicates and rigid identities.
-/
namespace Yulang.UnifiedInference.AssociatedBounds.OutputShare

open SccProjection
open SccProjection.Region (Lower visit)

/-- Saturate at two distinct rigid producers. -/
inductive Rigid where
  | none
  | one (id : Nat)
  | many
  deriving DecidableEq, Repr

def Rigid.merge : Rigid → Rigid → Rigid
  | .none, y => y
  | x, .none => x
  | .one i, .one j => if i = j then .one i else .many
  | _, _ => .many

/-- A proposed optional identity accounts for every rigid producer. -/
def Rigid.Allows (x : Rigid) (k : Option Nat) : Prop :=
  match x with
  | .none => True
  | .one i => k = some i
  | .many => False

theorem Rigid.allows_merge (x y : Rigid) (k : Option Nat) :
    (x.merge y).Allows k ↔ x.Allows k ∧ y.Allows k := by
  cases x <;> cases y <;> simp [merge, Allows]
  rename_i i j
  by_cases h : i = j
  · simp [h]
  · simp only [h, ↓reduceIte]
    grind

theorem Rigid.unique {x y : Rigid} (h : ∀ k, x.Allows k ↔ y.Allows k) : x = y := by
  cases x <;> cases y <;> simp_all [Allows]
  · cases h Option.none
  · cases h Option.none
  · exact Option.some.inj ((h _).mp rfl)

theorem Rigid.repeat (x : Rigid) : x.merge x = x :=
  Rigid.unique fun k => by rw [Rigid.allows_merge, and_self]

structure Flags where
  waiting : Nat → Bool
  rigid : Nat → Bool

structure State where
  reading : Lazy.State
  waiting : Bool
  rigid : Rigid

/-- Merge the two endpoint registers by the same push used for a single
producer. A missing second register means both endpoints coincide. -/
def State.merge (s t : State) : State :=
  ⟨s.reading.push t.reading.greatest t.reading.least,
    s.waiting || t.waiting, s.rigid.merge t.rigid⟩

variable {ι : Type} {q : Query ι} {f : Flags}

def scanList (q : Query ι) (f : Flags) (xs : List Nat) : State :=
  ⟨xs.foldl (Lazy.add q) Lazy.empty, xs.any f.waiting,
    xs.foldr (fun i acc => if f.rigid i then (Rigid.one i).merge acc else acc) .none⟩

def Correct (q : Query ι) (f : Flags) (xs : List Nat) (s : State) : Prop :=
  Accumulated q xs s.reading.expand ∧
  (s.waiting = true ↔ ∃ i ∈ xs, f.waiting i = true) ∧
  ∀ k, s.rigid.Allows k ↔ ∀ i ∈ xs, f.rigid i = true → k = some i

theorem scanList_correct (q : Query ι) (f : Flags) (xs : List Nat) :
    Correct q f xs (scanList q f xs) := by
  refine ⟨?_, List.any_eq_true, ?_⟩
  · simp only [scanList, Lazy.fold_eq]
    exact accumulated q xs
  · intro k
    simp only [scanList]
    induction xs with
    | nil => simp [Rigid.Allows]
    | cons i xs ih =>
      rw [List.foldr_cons, List.forall_mem_cons]
      cases f.rigid i
      · simpa using ih
      · simp only [↓reduceIte, Rigid.allows_merge, ih, true_implies]
        rfl

variable {s t : State} {xs ys : List Nat}

theorem Correct.no_rigid (h : Correct q f xs s) :
    s.rigid = .none ↔ ∀ i ∈ xs, f.rigid i ≠ true := by
  have spec := h.2.2 none
  cases hr : s.rigid <;> simp [hr, Rigid.Allows] at spec ⊢ <;> exact spec

private theorem has_rigid (h : Correct q f xs s) (some : s.rigid ≠ .none) :
    ∃ i ∈ xs, f.rigid i = true := by
  apply Classical.byContradiction
  intro no
  exact some (h.no_rigid.mpr fun i hi ri => no ⟨i, hi, ri⟩)

theorem Correct.one_rigid (h : Correct q f xs s) (j : Nat) :
    s.rigid = .one j ↔ j ∈ xs ∧ f.rigid j = true ∧
      ∀ i ∈ xs, f.rigid i = true → i = j := by
  constructor
  · intro one
    have same : ∀ i ∈ xs, f.rigid i = true → i = j := by
      have k := (h.2.2 (some j)).mp (by rw [one]; rfl)
      exact fun i hi r => (Option.some.inj (k i hi r)).symm
    obtain ⟨i, mem, r⟩ := has_rigid h (by simp [one])
    obtain rfl := same i mem r
    exact ⟨mem, r, same⟩
  · rintro ⟨mem, r, same⟩
    apply Rigid.unique
    intro k
    rw [h.2.2]
    exact ⟨fun all => all j mem r, fun e i hi ri => (same i hi ri).symm ▸ e⟩

theorem Correct.many_rigid (h : Correct q f xs s) :
    s.rigid = .many ↔ ∃ i ∈ xs, f.rigid i = true ∧
      ∃ j ∈ xs, f.rigid j = true ∧ i ≠ j := by
  constructor
  · intro many
    obtain ⟨i, mem, r⟩ := has_rigid h (by simp [many])
    refine ⟨i, mem, r, ?_⟩
    apply Classical.byContradiction
    intro no
    have one := (h.one_rigid i).mpr ⟨mem, r, fun j hj rj =>
      (Classical.byContradiction fun ne => no ⟨j, hj, rj, ne⟩ : i = j).symm⟩
    simp [many] at one
  · rintro ⟨i, hi, ri, j, hj, rj, ne⟩
    apply Rigid.unique
    intro k
    rw [h.2.2]
    exact ⟨fun all => ne (Option.some.inj ((all i hi ri).symm.trans (all j hj rj))),
      False.elim⟩

theorem Correct.merge (hs : Correct q f xs s) (ht : Correct q f ys t) :
    Correct q f (xs ++ ys) (s.merge t) := by
  obtain ⟨⟨_, _, l, u⟩, w, r⟩ := hs
  obtain ⟨⟨_, _, l', u'⟩, w', r'⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · rw [State.merge, Lazy.expand_push]
    refine ⟨Lower.normal_join .., Lower.normal_join .., fun tag => ?_, fun tag => ?_⟩
    · change (s.reading.expand.least.join t.reading.expand.least).Has tag ↔ _
      simp only [Lower.has_join, l, l', List.mem_append, or_and_right, exists_or]
    · change (s.reading.expand.greatest.join t.reading.expand.greatest).Has tag ↔ _
      simp only [Lower.has_join, u, u', List.mem_append, or_and_right, exists_or]
  · simp only [State.merge, Bool.or_eq_true, w, w', List.mem_append, or_and_right, exists_or]
  · intro k
    simp only [State.merge, Rigid.allows_merge, r, r', List.forall_mem_append]

theorem Correct.transport (hs : Correct q f xs s) (same : ∀ i, i ∈ xs ↔ i ∈ ys) :
    Correct q f ys s := by
  simpa only [Correct, Accumulated, same] using hs

def State.observe (s : State) : Range × Bool × Rigid :=
  (s.reading.expand, s.waiting, s.rigid)

theorem Correct.unique (hs : Correct q f xs s) (ht : Correct q f xs t) :
    s.observe = t.observe := by
  obtain ⟨⟨a, b, l, u⟩, w, r⟩ := hs
  obtain ⟨⟨a', b', l', u'⟩, w', r'⟩ := ht
  have lo := Lower.equal a a' fun tag => (l tag).trans (l' tag).symm
  have hi := Lower.equal b b' fun tag => (u tag).trans (u' tag).symm
  have rwRigid : s.rigid = t.rigid :=
    Rigid.unique fun k => (r k).trans (r' k).symm
  have rwWaiting := Bool.eq_iff_iff.mpr (w.trans w'.symm)
  change (Range.mk s.reading.expand.least s.reading.expand.greatest, s.waiting, s.rigid) =
    (t.reading.expand, t.waiting, t.rigid)
  rw [lo, hi, rwRigid, rwWaiting]

/-- Read only the new producers and one summary per frontier root.
No descendant list is an argument of this computation. -/
def reuse (q : Query ι) (f : Flags) (fresh roots : List Nat) (saved : Nat → State) : State :=
  roots.foldr (fun i acc => (saved i).merge acc) (scanList q f fresh)

theorem reuse_correct (q : Query ι) (f : Flags) (fresh roots : List Nat) (saved : Nat → State)
    (cache : ∀ i ∈ roots, Correct q f (visit q.graph i) (saved i)) :
    Correct q f (roots.flatMap (visit q.graph) ++ fresh) (reuse q f fresh roots saved) := by
  unfold reuse
  induction roots with
  | nil => exact scanList_correct q f fresh
  | cons i roots ih =>
    rw [List.flatMap_cons, List.append_assoc, List.foldr_cons]
    obtain ⟨first, rest⟩ := List.forall_mem_cons.mp cache
    exact first.merge (ih rest)

/-- The new region is predecessor-closed up to the cached roots.
Neither disjointness nor acyclicity is required. -/
structure Frontier (g : Graph) (start : Nat) (fresh roots : List Nat) : Prop where
  seed : start ∈ fresh ∨ start ∈ roots
  localPath : ∀ i ∈ fresh, Path g start i
  cachedPath : ∀ i ∈ roots, Path g start i
  closed : ∀ i ∈ fresh, ∀ j ∈ next g i, j ∈ fresh ∨ j ∈ roots

theorem Frontier.cover {g : Graph} {start : Nat} {fresh roots : List Nat}
    (h : Frontier g start fresh roots) (ok : Bounded g) (inside : start < g.size) (j : Nat) :
    j ∈ roots.flatMap (visit g) ++ fresh ↔ j ∈ visit g start := by
  have cached (i) (hi : i ∈ roots) := Region.correct ok ((h.cachedPath i hi).lt ok inside)
  rw [List.mem_append, List.mem_flatMap, (Region.correct ok inside).exact]
  constructor
  · rintro (⟨i, hi, hit⟩ | hit)
    · exact (h.cachedPath i hi).trans (((cached i hi).exact j).mp hit)
    · exact h.localPath j hit
  · intro path
    have immediate (i) (hit : i ∈ fresh ∨ i ∈ roots) :
        (∃ a ∈ roots, i ∈ visit g a) ∨ i ∈ fresh := by
      rcases hit with mem | mem
      · exact .inr mem
      · exact .inl ⟨i, mem, ((cached i mem).exact i).mpr .start⟩
    induction path with
    | start => exact immediate _ h.seed
    | @step i j _ edge ih =>
      rcases ih with ⟨a, ha, p⟩ | mem
      · exact .inl ⟨a, ha, ((cached a ha).exact j).mpr
          (.step (((cached a ha).exact i).mp p) edge)⟩
      · exact immediate _ (h.closed i mem j edge)

/-- Additional existential flags share this frontier. For example a
non-leaf or nonempty lower bound can exclude a rigid assumption independently
of waiting for an output. -/
theorem reuse_any {g : Graph} {start : Nat} {fresh roots : List Nat}
    (front : Frontier g start fresh roots)
    (ok : Bounded g) (inside : start < g.size)
    (test saved : Nat → Bool)
    (cache : ∀ i ∈ roots, saved i = true ↔ ∃ j ∈ visit g i, test j = true) :
    (roots.any saved || fresh.any test) = true ↔ ∃ j, Path g start j ∧ test j = true := by
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  simp only [← (Region.correct ok inside).exact, ← front.cover ok inside,
    List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨i, hi, yes⟩ | ⟨j, hj, yes⟩)
    · obtain ⟨j, hj, hit⟩ := (cache i hi).mp yes
      exact ⟨j, .inl ⟨i, hi, hj⟩, hit⟩
    · exact ⟨j, .inr hj, yes⟩
  · rintro ⟨j, (⟨i, hi, hj⟩ | hj), yes⟩
    · exact .inl ⟨i, hi, (cache i hi).mpr ⟨j, hj, yes⟩⟩
    · exact .inr ⟨j, hj, yes⟩

/-- The merged result is itself suitable for subsequent reuse. -/
theorem reuse_cache (q : Query ι) (f : Flags) (fresh roots : List Nat) (saved : Nat → State)
    (cache : ∀ i ∈ roots, Correct q f (visit q.graph i) (saved i))
    (front : Frontier q.graph q.start fresh roots)
    (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    Correct q f (visit q.graph q.start) (reuse q f fresh roots saved) :=
  (reuse_correct q f fresh roots saved cache).transport (front.cover ok inside)

theorem reuse_eq_of_cover (q : Query ι) (f : Flags) (fresh roots : List Nat) (saved : Nat → State)
    (cache : ∀ i ∈ roots, Correct q f (visit q.graph i) (saved i))
    (cover : ∀ i, i ∈ roots.flatMap (visit q.graph) ++ fresh ↔ i ∈ visit q.graph q.start) :
    (reuse q f fresh roots saved).observe = (scanList q f (visit q.graph q.start)).observe :=
  ((reuse_correct q f fresh roots saved cache).transport cover).unique (scanList_correct ..)

/-- Reuse computes exactly both scalar endpoints of OutputScan.scan.
Waiting is existential, and a rigid is admissible precisely when every
reachable rigid producer has that same identity. -/
theorem reuse_exact (q : Query ι) (f : Flags) (fresh roots : List Nat) (saved : Nat → State)
    (cache : ∀ i ∈ roots, Correct q f (visit q.graph i) (saved i))
    (front : Frontier q.graph q.start fresh roots)
    (ok : Bounded q.graph) (inside : q.start < q.graph.size) :
    let out := reuse q f fresh roots saved
    out.reading.expand = scan q ∧
    (out.waiting = true ↔ ∃ i, Path q.graph q.start i ∧ f.waiting i = true) ∧
    ∀ k, out.rigid.Allows k ↔ ∀ i, Path q.graph q.start i → f.rigid i = true → k = some i := by
  have h := reuse_cache q f fresh roots saved cache front ok inside
  refine ⟨?_, ?_, ?_⟩
  · have obs := h.unique (scanList_correct ..)
    exact (congrArg Prod.fst obs).trans (Lazy.same q)
  · simpa only [(Region.correct ok inside).exact] using h.2.1
  · simpa only [(Region.correct ok inside).exact] using h.2.2

end Yulang.UnifiedInference.AssociatedBounds.OutputShare
