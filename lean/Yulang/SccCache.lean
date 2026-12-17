import Yulang.SccCondensation

/-! Project once per representative and reuse the rows at all member
ports. This part also covers other accepted traces, including ones
that redirect an unseeded alias. A root need not be its own root. -/
namespace Yulang.UnifiedInference.SccProjection

namespace Trace

variable {t : Trace}

theorem input_bounds (ok : t.accepts = true) :
    Bounded t.before ∧ ∀ s ∈ t.seeds, s < t.before.size := by
  simp only [accepts, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨_, seeds⟩, edges⟩, _⟩, _⟩ := ok
  refine ⟨?_, fun s hs => of_decide_eq_true (List.all_eq_true.mp seeds s hs)⟩
  intro i j edge
  have hi := source_lt edge
  rw [next, Array.getElem?_eq_getElem hi] at edge
  exact of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true.mp edges i hi) j edge)

private theorem root_ok (ok : t.accepts = true) (i : Fin t.before.size) :
    t.root i < t.after.size ∧ t.root i ∈ t.roots := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨after, size⟩, valid⟩, _⟩, _⟩, _⟩, _⟩ := ok
  have hi : i.val < t.roots.size := size.symm ▸ i.isLt
  rw [root, Array.getElem?_eq_getElem hi, after]
  exact ⟨of_decide_eq_true (Array.all_eq_true.mp valid _ hi),
    Array.mem_iff_getElem.mpr ⟨_, hi, rfl⟩⟩

/-- Store one list per used target. Filtering the original sequence
preserves the identity, order and multiplicity of the input seeds. -/
def table (t : Trace) : Array (List Nat) :=
  let used := Std.HashSet.ofList t.roots.toList
  Array.ofFn fun i : Fin t.after.size =>
    if i.val ∈ used then
      let seen := reachable t.after i
      t.seeds.filter fun s => seen.contains (t.root s)
    else []

theorem table_exact (ok : t.accepts = true) (i : Fin t.before.size) :
    t.table[t.root i]? = t.supports false i := by
  obtain ⟨xs, raw, compact⟩ := t.identical ok i
  obtain ⟨seen, found⟩ := search_total t.after (t.root i)
  obtain ⟨hi, used⟩ := root_ok ok i
  rw [raw, ← compact]
  simp [table, hi, used, supports, reachable, found]

/-- Each per-list fold can also be shared across the members. -/
def prepare {β : Type} (t : Trace) (f : List Nat → β) : Nat → β :=
  let answers := t.table.map f
  fun i => answers[t.root i]?.getD (f [])

theorem prepare_exact {β : Type} (ok : t.accepts = true) (f : List Nat → β)
    (i : Fin t.before.size) :
    t.prepare f i = f ((t.supports false i).getD []) := by
  obtain ⟨xs, raw, _⟩ := t.identical ok i
  simp [prepare, table_exact ok i, raw]

end Trace

open InfiniteOperationalCorrespondence (CoreType CoreComp)
open RecursiveRows (SetRow)

variable {n : Nat} {Key α : Type}

def Ports.Valid (p : Ports α) := p.values.accepts = true ∧ p.rows.accepts = true

def Ports.shared (p : Ports α) (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    α → CoreComp n Key :=
  let values := p.values.prepare fun xs =>
    xs.foldr (fun s k => StructuralBase.Ty.union (v s) k) StructuralBase.Ty.bottom
  let rows := p.rows.prepare fun xs mark => ∃ s ∈ xs, r s mark
  fun a => (values (p.valueAt a), rows (p.rowAt a))

theorem Ports.shared_eq {p : Ports α} (ok : p.Valid)
    (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    p.shared v r = p.eval false v r := by
  funext a
  simp only [shared, eval, Trace.prepare_exact ok.1, Trace.prepare_exact ok.2]

/-- No SCC labeling or compact adjacency lists are required from
the caller. It supplies only the original graphs, seeds and reads. -/
structure Input (α : Type) where
  values : Graph
  rows : Graph
  valueSeeds : List Nat
  rowSeeds : List Nat
  valueAt : α → Fin values.size
  rowAt : α → Fin rows.size

namespace Input
variable (d : Input α)

def ports : Ports α :=
  ⟨Components.project d.values d.valueSeeds, Components.project d.rows d.rowSeeds,
    d.valueAt, d.rowAt⟩

def Valid : Prop :=
  (Bounded d.values ∧ ∀ s ∈ d.valueSeeds, s < d.values.size) ∧
  (Bounded d.rows ∧ ∀ s ∈ d.rowSeeds, s < d.rows.size)

theorem accepted : d.ports.Valid ↔ d.Valid :=
  ⟨fun ok => ⟨Trace.input_bounds ok.1, Trace.input_bounds ok.2⟩,
    fun h => ⟨Components.accepts h.1.1 h.1.2, Components.accepts h.2.1 h.2.2⟩⟩

/-- Direct per-read search of the original arrays. -/
def reference (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) (a : α) : CoreComp n Key :=
  let vs := reachable d.values (d.valueAt a)
  let rs := reachable d.rows (d.rowAt a)
  let lower := (d.valueSeeds.filter vs.contains).foldr
    (fun s k => StructuralBase.Ty.union (v s) k) StructuralBase.Ty.bottom
  (lower, fun mark => ∃ s ∈ d.rowSeeds.filter rs.contains, r s mark)

theorem reference_eq (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    d.ports.eval false v r = d.reference v r := by
  funext a
  obtain ⟨_, values⟩ := search_total d.values (d.valueAt a)
  obtain ⟨_, rows⟩ := search_total d.rows (d.rowAt a)
  simp [ports, Components.project, Ports.eval, Trace.supports, reference, reachable, values, rows]

theorem shared_eq (valid : d.Valid) (v : Nat → CoreType n Key) (r : Nat → SetRow n Key) :
    d.ports.shared v r = d.reference v r :=
  (Ports.shared_eq ((accepted d).mpr valid) v r).trans (d.reference_eq v r)

end Input

end Yulang.UnifiedInference.SccProjection
