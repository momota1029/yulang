import Yulang.SccLocalPaths

/-! Verify a projection trace without searching from every vertex.

`check_iff` describes the local obligations. The checker derives all
path witnesses from the input graph. A removed empty component needs
no outgoing edge. For an alias only the path to its final root matters.
`accepts` transfers success to the original full traversal checker. -/
namespace Yulang.UnifiedInference.SccProjection.Local

open Components (Edge edges mem_edges)
variable {t : Trace} {i j : Nat}

/-- The same bounds as the full traversal checker. -/
def shape (t : Trace) : Bool :=
  let valid := fun j => decide (j < t.before.size)
  t.after.size == t.before.size && t.roots.size == t.before.size &&
    t.roots.all valid && t.seeds.all valid &&
    t.before.all (fun xs => xs.all valid) && t.after.all (fun xs => xs.all valid)

/-- If a row is not live its root has no successor and is not a seed
root. No path from that root can reach a seed root. -/
def Live (t : Trace) (i : Nat) : Prop :=
  t.root i ∈ t.seeds.map t.root ∨ next t.after (t.root i) ≠ []

structure Laws (t : Trace) : Prop where
  bounds : shape t = true
  inward : ∀ i, i < t.before.size → Path (interior t) i (t.root i)
  seed : ∀ s ∈ t.seeds, Path (interior t) (t.root s) s
  forward : ∀ i j, j ∈ next t.before i → Live t j →
    t.root i = t.root j ∨ t.root j ∈ next t.after (t.root i)
  backward : ∀ a b, b ∈ next t.after a →
    ∃ i j, j ∈ next t.before i ∧ Path (interior t) (t.root i) i ∧
      t.root i = a ∧ t.root j = b

private def push (t : Trace) (seeds : Seen) (out : Std.HashSet Edge) (e : Edge) : Bool :=
  let a := t.root e.1
  let b := t.root e.2
  if seeds.contains b || !(next t.after b).isEmpty then a == b || out.contains (a, b)
  else true

def witnesses (t : Trace) (reached : Seen) (es : List Edge) : List Edge :=
  (es.filter fun e => reached.contains e.1).map fun e => (t.root e.1, t.root e.2)

/-- Two shared traversals and local checks, including dropped edges.
Each index is built outside the predicate that queries it. -/
def check (t : Trace) : Bool :=
  shape t &&
  let inside := interior t
  let starts := fixed t
  let toRoot := flood (Components.transpose inside) starts
  let fromRoot := flood inside starts
  let before := edges t.before
  let after := edges t.after
  let seeds := Std.HashSet.ofList (t.seeds.map t.root)
  let out := Std.HashSet.ofList after
  let justified := Std.HashSet.ofList (witnesses t fromRoot before)
  (List.range t.before.size).all toRoot.contains &&
    t.seeds.all fromRoot.contains &&
    before.all (push t seeds out) && after.all justified.contains

theorem shape_bounds (ok : shape t = true) :
    Bounded t.before ∧ (∀ i, i < t.before.size → t.root i < t.before.size) ∧
      ∀ s ∈ t.seeds, s < t.before.size := by
  simp only [shape, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨_, size⟩, roots⟩, seeds⟩, before⟩, _⟩ := ok
  refine ⟨?_, ?_, fun s h => of_decide_eq_true (List.all_eq_true.mp seeds _ h)⟩
  · intro i j edge
    have hi := source_lt edge
    rw [next, Array.getElem?_eq_getElem hi] at edge
    exact of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true.mp before i hi) _ edge)
  · intro i hi
    have less : i < t.roots.size := size.symm ▸ hi
    rw [Trace.root, Array.getElem?_eq_getElem less]
    exact of_decide_eq_true (Array.all_eq_true.mp roots i less)

private theorem push_iff :
    push t (Std.HashSet.ofList (t.seeds.map t.root))
      (Std.HashSet.ofList (edges t.after)) (i, j) = true ↔
      (Live t j → t.root i = t.root j ∨ t.root j ∈ next t.after (t.root i)) := by
  have rule {p : Prop} [Decidable p] (b : Bool) :
      (if p then b else true) = true ↔ (p → b = true) := by split <;> simp [*]
  unfold push
  dsimp only
  rw [rule]
  simp [Live, mem_edges]

private theorem justified_iff (ok : shape t = true) {a b : Nat} :
    (a, b) ∈ witnesses t (outward t) (edges t.before) ↔
      ∃ i j, j ∈ next t.before i ∧ Path (interior t) (t.root i) i ∧
        t.root i = a ∧ t.root j = b := by
  have positions := (shape_bounds ok).2.1
  rw [witnesses, List.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, mem, eq⟩
    obtain ⟨edge, reached⟩ := List.mem_filter.mp mem
    have e := mem_edges.mp edge
    have hi := source_lt e
    exact ⟨i, j, e, (outward_iff t hi (positions i hi)).mp
      (Std.HashSet.contains_iff_mem.mp reached), Prod.mk.inj eq⟩
  · rintro ⟨i, j, edge, path, rfl, rfl⟩
    have hi := source_lt edge
    exact ⟨(i, j), List.mem_filter.mpr ⟨mem_edges.mpr edge,
      Std.HashSet.contains_iff_mem.mpr ((outward_iff t hi (positions i hi)).mpr path)⟩, rfl⟩

theorem check_iff : check t = true ↔ Laws t := by
  change (shape t && ((List.range t.before.size).all (inward t).contains &&
    t.seeds.all (outward t).contains &&
    (edges t.before).all (push t (Std.HashSet.ofList (t.seeds.map t.root))
      (Std.HashSet.ofList (edges t.after))) &&
    (edges t.after).all (Std.HashSet.ofList
      (witnesses t (outward t) (edges t.before))).contains)) = true ↔ _
  simp only [Bool.and_eq_true, List.all_eq_true, Std.HashSet.contains_iff_mem,
    Std.HashSet.mem_ofList, List.contains_iff_mem, List.mem_range]
  constructor
  · rintro ⟨ok, ⟨⟨back, seeds⟩, project⟩, justify⟩
    obtain ⟨valid, positions, active⟩ := shape_bounds ok
    refine ⟨ok, fun i hi => (inward_iff t valid hi (positions i hi)).mp (back i hi), ?_,
      fun i j edge => push_iff.mp (project (i, j) (mem_edges.mpr edge)),
      fun a b edge => (justified_iff ok).mp (justify (a, b) (mem_edges.mpr edge))⟩
    intro s mem
    have hs := active s mem
    exact (outward_iff t hs (positions s hs)).mp (seeds s mem)
  · intro laws
    obtain ⟨valid, positions, active⟩ := shape_bounds laws.bounds
    refine ⟨laws.bounds, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun i hi => (inward_iff t valid hi (positions i hi)).mpr (laws.inward i hi)
    · intro s mem
      have hs := active s mem
      exact (outward_iff t hs (positions s hs)).mpr (laws.seed s mem)
    · rintro ⟨i, j⟩ mem
      exact push_iff.mpr (laws.forward i j (mem_edges.mp mem))
    · rintro ⟨a, b⟩ mem
      exact (justified_iff laws.bounds).mpr (laws.backward a b (mem_edges.mp mem))

namespace Laws

theorem root_fixed (h : Laws t) (hi : i < t.before.size) : t.root (t.root i) = t.root i :=
  (interior_path t (h.inward i hi)).2.symm

/-- Propagate liveness backwards. Edges into dead components carry no
seed and therefore need not survive. -/
theorem project (h : Laws t) (path : Path t.before i j) (live : Live t j) :
    Live t i ∧ Path t.after (t.root i) (t.root j) := by
  induction path with
  | start => exact ⟨live, .start⟩
  | @step x y _ edge ih =>
    rcases h.forward x y edge live with same | moved
    · unfold Live at live
      rw [← same] at live ⊢
      exact ih live
    · have active : Live t x :=
        .inr fun empty => by rw [empty] at moved; cases moved
      exact ⟨(ih active).1, .step (ih active).2 moved⟩

/-- A retained edge has a real interior path to its source, one old
edge, and a path along the target's redirects to its final root. -/
theorem lift (h : Laws t) (path : Path t.after i j) : Path t.before i j := by
  induction path with
  | start => exact .start
  | @step a b _ edge ih =>
    obtain ⟨x, y, old, access, rfl, rfl⟩ := h.backward a b edge
    have before := (interior_path t access).1
    have after := (interior_path t (h.inward y ((shape_bounds h.bounds).1 old))).1
    exact (Path.step (ih.trans before) old).trans after

theorem paths (h : Laws t) (hi : i < t.before.size) {s : Nat} (seed : s ∈ t.seeds) :
    Path t.before i s ↔ Path t.after (t.root i) (t.root s) := by
  constructor
  · intro p
    exact (h.project p (.inl (List.mem_map_of_mem seed))).2
  · intro p
    exact (interior_path t (h.inward i hi)).1.trans
      ((h.lift p).trans (interior_path t (h.seed s seed)).1)

/-- The seed sequence is preserved verbatim. This includes multiple
seeds in a single SCC and repeated occurrences of a seed. -/
theorem supports (h : Laws t) (hi : i < t.before.size) :
    ∃ xs, t.supports false i = some xs ∧ t.supports true i = some xs := by
  obtain ⟨before, raw⟩ := search_total t.before i
  obtain ⟨after, compact⟩ := search_total t.after (t.root i)
  simp [Trace.supports, raw, compact]
  apply List.filter_congr
  intro s seed
  exact Bool.eq_iff_iff.mpr (by
    simp only [Std.HashSet.contains_iff_mem, search_exact compact, search_exact raw, h.paths hi seed])

end Laws

theorem accepts (ok : check t = true) : t.accepts = true := by
  have h := check_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨h.bounds, List.all_eq_true.mpr ?_⟩
  intro i mem
  obtain ⟨xs, raw, compact⟩ := h.supports (List.mem_range.mp mem)
  simp [raw, compact]

theorem ports {α : Type} {p : Ports α}
    (values : check p.values = true) (rows : check p.rows = true) : p.Valid :=
  ⟨accepts values, accepts rows⟩

end Yulang.UnifiedInference.SccProjection.Local
