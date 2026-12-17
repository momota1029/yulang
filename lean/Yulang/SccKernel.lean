import Yulang.SccKernelReach

/-! A proof-by-reduction frontend to the local trace checker. The input
is the same trace. Internally use list scans and natural-number masks
in place of array predicates and hash buckets. -/
namespace Yulang.UnifiedInference.SccProjection.Kernel

open Components (Edge edges mem_edges transpose transpose_edge)
open Local (Live interior fixed interior_size interior_edge interior_bounded shape_bounds Laws)
variable {t : Trace}

private def shape (t : Trace) : Bool :=
  let valid := fun j => decide (j < t.before.size)
  t.after.size == t.before.size && t.roots.size == t.before.size &&
    t.roots.toList.all valid && t.seeds.all valid &&
    t.before.toList.all (fun xs => xs.all valid) &&
    t.after.toList.all (fun xs => xs.all valid)

private theorem shape_eq (t : Trace) : shape t = Local.shape t := by
  simp only [shape, Local.shape, Array.all_toList]

private def inside (t : Trace) : List Edge :=
  (edges t.before).filter fun e => t.root e.1 == t.root e.2

private def fromRoots (t : Trace) := close t.before.size (inside t) (fixed t)
private def toRoots (t : Trace) := close t.before.size ((inside t).map Prod.swap) (fixed t)

private def push (t : Trace) (seeds : Nat) (e : Edge) : Bool :=
  let a := t.root e.1
  let b := t.root e.2
  if seeds.testBit b || !(next t.after b).isEmpty then a == b || (next t.after a).contains b
  else true

private def witnesses (t : Trace) (reached : Nat) (es : List Edge) : List Edge :=
  (es.filter fun e => reached.testBit e.1).map fun e => (t.root e.1, t.root e.2)

def check (t : Trace) : Bool :=
  shape t &&
  let old := edges t.before
  let inner := old.filter fun e => t.root e.1 == t.root e.2
  let starts := fixed t
  let toRoot := close t.before.size (inner.map Prod.swap) starts
  let fromRoot := close t.before.size inner starts
  let justified := witnesses t fromRoot old
  (List.range t.before.size).all toRoot.testBit &&
    t.seeds.all fromRoot.testBit &&
    old.all (push t (mask (t.seeds.map t.root))) &&
    (edges t.after).all justified.contains

private theorem inside_iff (t : Trace) (i j : Nat) :
    (i,j) ∈ inside t ↔ j ∈ next (interior t) i := by
  simp [inside, mem_edges, interior_edge]

private theorem from_iff (ok : Local.shape t = true) {i : Nat} (hi : i < t.before.size) :
    (fromRoots t).testBit i = true ↔ Path (interior t) (t.root i) i := by
  obtain ⟨valid, root, _⟩ := shape_bounds ok
  have paths := close_iff (interior_bounded t valid) (inside_iff t) (fixed t) i
  rw [interior_size] at paths
  exact paths.trans ((Local.flood_iff (by simpa using hi : i < (interior t).size)).symm.trans
    (Local.outward_iff t hi (root i hi)))

private theorem backwards {g : Graph} {es : List Edge} (valid : Bounded g)
    (edges : ∀ a b, (a,b) ∈ es ↔ b ∈ next g a) (ss : List Nat) {i : Nat} (hi : i < g.size) :
    (close g.size (es.map Prod.swap) ss).testBit i = true ↔ i ∈ Local.flood (transpose g) ss := by
  have rev : Bounded (transpose g) := by
    intro a b e
    rw [transpose, Components.size_scatter]
    exact source_lt ((transpose_edge valid).mp e)
  have rows (a b : Nat) : (a,b) ∈ es.map Prod.swap ↔ b ∈ next (transpose g) a := by
    rw [transpose_edge valid, ← edges]
    constructor
    · intro h
      obtain ⟨⟨x,y⟩, edge, eq⟩ := List.mem_map.mp h
      cases eq
      exact edge
    · exact fun h => List.mem_map.mpr ⟨(b,a), h, rfl⟩
  have size : (transpose g).size = g.size := Components.size_scatter _ _
  have lt : i < (transpose g).size := by rwa [size]
  rw [Local.flood_iff lt, ← size]
  exact close_iff rev rows ss i

private theorem to_iff (ok : Local.shape t = true) {i : Nat} (hi : i < t.before.size) :
    (toRoots t).testBit i = true ↔ Path (interior t) i (t.root i) := by
  obtain ⟨valid, root, _⟩ := shape_bounds ok
  have lt : i < (interior t).size := by simpa using hi
  rw [← Local.inward_iff t valid hi (root i hi), Local.inward, toRoots, ← interior_size t]
  exact backwards (interior_bounded t valid) (inside_iff t) _ lt

private theorem push_iff {i j : Nat} :
    push t (mask (t.seeds.map t.root)) (i, j) = true ↔
      (Live t j → t.root i = t.root j ∨ t.root j ∈ next t.after (t.root i)) := by
  have rule {p : Prop} [Decidable p] (b : Bool) :
      (if p then b else true) = true ↔ (p → b = true) := by split <;> simp [*]
  unfold push
  dsimp only
  rw [rule]
  simp [Live, bit_mask]

private theorem justified_iff (ok : Local.shape t = true) {a b : Nat} :
    (a, b) ∈ witnesses t (fromRoots t) (edges t.before) ↔
      ∃ i j, j ∈ next t.before i ∧ Path (interior t) (t.root i) i ∧
        t.root i = a ∧ t.root j = b := by
  rw [witnesses, List.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, mem, eq⟩
    obtain ⟨edge, reached⟩ := List.mem_filter.mp mem
    have e := mem_edges.mp edge
    exact ⟨i, j, e, (from_iff ok (source_lt e)).mp reached, Prod.mk.inj eq⟩
  · rintro ⟨i, j, edge, path, rfl, rfl⟩
    exact ⟨(i, j), List.mem_filter.mpr ⟨mem_edges.mpr edge,
      (from_iff ok (source_lt edge)).mpr path⟩, rfl⟩

theorem check_iff : check t = true ↔ Laws t := by
  change (shape t && ((List.range t.before.size).all (toRoots t).testBit &&
    t.seeds.all (fromRoots t).testBit &&
    (edges t.before).all (push t (mask (t.seeds.map t.root))) &&
    (edges t.after).all (witnesses t (fromRoots t) (edges t.before)).contains)) = true ↔ _
  simp only [shape_eq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_range]
  constructor
  · rintro ⟨ok, ⟨⟨back, seeds⟩, project⟩, justify⟩
    refine ⟨ok, fun i hi => (to_iff ok hi).mp (back i hi), ?_,
      fun i j edge => push_iff.mp (project (i, j) (mem_edges.mpr edge)),
      fun a b edge => (justified_iff ok).mp (justify (a, b) (mem_edges.mpr edge))⟩
    intro s mem
    exact (from_iff ok ((shape_bounds ok).2.2 s mem)).mp (seeds s mem)
  · intro h
    refine ⟨h.bounds, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun i hi => (to_iff h.bounds hi).mpr (h.inward i hi)
    · intro s mem
      exact (from_iff h.bounds ((shape_bounds h.bounds).2.2 s mem)).mpr (h.seed s mem)
    · rintro ⟨i, j⟩ mem
      exact push_iff.mpr (h.forward i j (mem_edges.mp mem))
    · rintro ⟨a, b⟩ mem
      exact (justified_iff h.bounds).mpr (h.backward a b (mem_edges.mp mem))

theorem check_eq (t : Trace) : check t = Local.check t :=
  Bool.eq_iff_iff.mpr (check_iff.trans Local.check_iff.symm)

theorem accepts (ok : check t = true) : t.accepts = true :=
  Local.accepts ((check_eq t) ▸ ok)

end Yulang.UnifiedInference.SccProjection.Kernel
