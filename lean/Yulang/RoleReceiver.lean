import Yulang.SccScalarRead
import Yulang.AssociatedBounds

/-!
# Reopening the scalar part of a role input (§6.3)

An unresolved receiver may contain both a variable and a concrete lower
bound. For example, the receiver of (if c: x else: 1).f includes int even
if x has no concrete bound when the scheme is written. Keeping the same
set of variables cannot by itself preserve the receiver.

Here the sharing analysis provides a group of demands and a map of input
aliases. We prove equality with the original reachability specification for
*every* such group, renaming and instantiation, including a cyclic input graph.
Deciding which uses share a dictionary, and the correspondence of dictionary
bodies and runtime conversions, are separate obligations.
-/
namespace Yulang.UnifiedInference.AssociatedBounds.RoleReceiver

open SccProjection (Graph Path Bounded next Trace)
open SccProjection.Region (Lower compactIds compactIds_mem Registered Seeded
  scalar lower lower_exact ids_mem)

abbrev Input := List Nat × Lower

/-- Sort the renamed input variables once. Fixed contributions are joined
independently, so they never serve as evidence of variable sharing. -/
def group (alias : Nat → Nat) (ds : List Input) : Input :=
  (compactIds (ds.flatMap fun d => d.1.map alias),
   ds.foldl (fun b d => b.join d.2) Lower.empty)

def Holds (meaning : Nat → Prop) (d : Input) (t : Tag) :=
  d.2.Has t ∨ ∃ i ∈ d.1, meaning i

private theorem fold (ds : List Input) (b : Lower) (t : Tag) :
    (ds.foldl (fun a d => a.join d.2) b).Has t ↔ b.Has t ∨ ∃ d ∈ ds, d.2.Has t := by
  induction ds generalizing b with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldl_cons, ih, Lower.has_join]
    simp [or_assoc]

theorem group_exact (alias : Nat → Nat) (meaning : Nat → Prop) (ds : List Input) (t : Tag) :
    Holds meaning (group alias ds) t ↔ ∃ d ∈ ds, Holds (meaning ∘ alias) d t := by
  simp only [group, Holds, fold, Lower.has_empty, false_or, compactIds_mem,
    List.mem_flatMap, List.mem_map, Function.comp_apply]
  constructor
  · rintro (⟨d, m, h⟩ | ⟨_, ⟨d, m, i, h, rfl⟩, x⟩)
    · exact ⟨d, m, .inl h⟩
    · exact ⟨d, m, .inr ⟨i, h, x⟩⟩
  · rintro ⟨d, m, h | ⟨i, h, x⟩⟩
    · exact .inl ⟨d, m, h⟩
    · exact .inr ⟨alias i, ⟨d, m, i, h, rfl⟩, x⟩

variable {tr : Trace} {entries : List (Nat × Nat)} {a : Array Lower}

def Original (tr : Trace) (entries : List (Nat × Nat)) (a : Array Lower)
    (i : Fin tr.before.size) (meaning : Nat → Prop) (t : Tag) :=
  ∃ s, Path tr.before i s ∧ ((lower a s).Has t ∨ ∃ x, (s, x) ∈ entries ∧ meaning x)

theorem projected (ok : SccProjection.Local.check tr) (live : Registered tr entries)
    (size : a.size = tr.before.size) (seeded : Seeded tr a)
    (i : Fin tr.before.size) (meaning : Nat → Prop) (t : Tag) :
    Holds meaning (scalar tr entries a i) t ↔ Original tr entries a i meaning t := by
  unfold Holds
  have variables (x : Nat) : x ∈ (scalar tr entries a i).1 ↔
      ∃ s, (s, x) ∈ entries ∧ Path tr.before i s :=
    ids_mem (SccProjection.Local.accepts ok) live i x
  have fixed : (scalar tr entries a i).2.Has t ↔
      ∃ s, Path tr.before i s ∧ (lower a s).Has t := lower_exact ok size seeded i t
  simp only [variables, fixed]
  constructor
  · rintro (⟨s, path, h⟩ | ⟨x, ⟨s, m, path⟩, h⟩)
    · exact ⟨s, path, .inl h⟩
    · exact ⟨s, path, .inr ⟨x, m, h⟩⟩
  · rintro ⟨s, path, h | ⟨x, m, h⟩⟩
    · exact .inl ⟨s, path, h⟩
    · exact .inr ⟨x, ⟨s, m, path⟩, h⟩

variable {ι : Type} {q : Query ι} {d : Input} {i j : Nat}

def atPort (q : Query ι) (i : Nat) : Query ι := {q with start := i}

/-- A single variable with a fixed contribution still needs a fresh port.
Putting that contribution on the original port changes its other uses. -/
def fresh (q : Query ι) (d : Input) : Query ι :=
  {q with
    graph := q.graph.push d.1
    start := q.graph.size
    terms := fun i => if i = q.graph.size then .fixed d.2 else q.terms i}

def reopen (q : Query ι) (d : Input) : Query ι :=
  match d.1 with
  | [x] => if d.2 = Lower.empty then atPort q x else fresh q d
  | _ => fresh q d

def Inside (q : Query ι) (d : Input) := ∀ x ∈ d.1, x < q.graph.size

private theorem old_path (bounds : Bounded q.graph) (inside : i < q.graph.size) :
    Path (fresh q d).graph i j ↔ Path q.graph i j := by
  have edge (k) (h : k < q.graph.size) :
      next (fresh q d).graph k = next q.graph k := by
    simp [next, fresh, Array.getElem?_push, Nat.ne_of_lt h]
  constructor
  · intro p
    induction p with
    | start => exact .start
    | step _ e ih => exact .step ih (by rwa [edge _ (ih.lt bounds inside)] at e)
  · intro p
    induction p with
    | start => exact .start
    | step h e ih => exact .step ih (by rwa [edge _ (h.lt bounds inside)])

private theorem fresh_path (bounds : Bounded q.graph) (ports : Inside q d) :
    Path (fresh q d).graph q.graph.size j ↔
      j = q.graph.size ∨ ∃ x ∈ d.1, Path q.graph x j := by
  have edges : next (fresh q d).graph q.graph.size = d.1 := by
    simp [fresh, next]
  constructor
  · intro p
    induction p with
    | start => exact .inl rfl
    | step _ e ih =>
      rcases ih with rfl | ⟨x, mem, path⟩
      · exact .inr ⟨_, by rwa [edges] at e, .start⟩
      · have h := (old_path (d := d) bounds (ports x mem)).mpr path
        exact .inr ⟨x, mem, (old_path bounds (ports x mem)).mp (.step h e)⟩
  · rintro (rfl | ⟨x, mem, path⟩)
    · exact .start
    · exact (Path.step Path.start (by rw [edges]; exact mem)).trans
        ((old_path bounds (ports x mem)).mpr path)

def value (q : Query ι) (ξ : ι → Fresh.Base) (t : Tag) (x : Nat) :=
  Denotes (atPort q x) ξ t

/-- A new join adds no reachable producer to any of the existing ports. -/
theorem unchanged (bounds : Bounded q.graph) (inside : i < q.graph.size)
    (ξ : ι → Fresh.Base) (t : Tag) (d : Input) :
    value (fresh q d) ξ t i ↔ value q ξ t i := by
  constructor
  · rintro ⟨j, p, h⟩
    have prev := (old_path (d := d) bounds inside).mp p
    exact ⟨j, prev, by
      simpa [atPort, fresh, Nat.ne_of_lt (prev.lt bounds inside)] using h⟩
  · rintro ⟨j, p, h⟩
    have path : Path q.graph i j := p
    exact ⟨j, (old_path (d := d) bounds inside).mpr p, by
      simpa [atPort, fresh, Nat.ne_of_lt (path.lt bounds inside)] using h⟩

private theorem fresh_exact (bounds : Bounded q.graph) (ports : Inside q d)
    (ξ : ι → Fresh.Base) (t : Tag) :
    Denotes (fresh q d) ξ t ↔ Holds (value q ξ t) d t := by
  constructor
  · rintro ⟨j, p, h⟩
    rcases (fresh_path bounds ports).mp p with rfl | ⟨x, mem, path⟩
    · exact .inl (by simpa [fresh, Source.atChoice] using h)
    · exact .inr ⟨x, mem, j, path, by
        simpa [atPort, fresh, Nat.ne_of_lt (path.lt bounds (ports x mem))] using h⟩
  · rintro (h | ⟨x, mem, j, p, h⟩)
    · exact ⟨_, .start, by simpa [fresh, Source.atChoice] using h⟩
    · have path : Path q.graph x j := p
      exact ⟨j, (fresh_path bounds ports).mpr (.inr ⟨x, mem, p⟩), by
        simpa [atPort, fresh, Nat.ne_of_lt (path.lt bounds (ports x mem))] using h⟩

theorem reopened (bounds : Bounded q.graph) (ports : Inside q d)
    (ξ : ι → Fresh.Base) (t : Tag) :
    Denotes (reopen q d) ξ t ↔ Holds (value q ξ t) d t := by
  rw [reopen]
  split
  · rename_i x e
    split
    · rename_i empty
      simp [Holds, e, empty, Lower.has_empty, value]
    · exact fresh_exact bounds ports ξ t
  · exact fresh_exact bounds ports ξ t

/-- The caller's port numbers are independent of the sorted scheme IDs. -/
def bind (port : Nat → Nat) (d : Input) : Input := (d.1.map port, d.2)

theorem bound (meaning : Nat → Prop) (port : Nat → Nat) (d : Input) (t : Tag) :
    Holds meaning (bind port d) t ↔ Holds (meaning ∘ port) d t := by
  simp only [Holds, bind, List.mem_map, Function.comp_apply]
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨_, ⟨x, m, rfl⟩, h⟩
    exact ⟨x, m, h⟩
  · rintro ⟨x, m, h⟩
    exact ⟨_, ⟨x, m, rfl⟩, h⟩

def receiver (tr : Trace) (entries : List (Nat × Nat)) (a : Array Lower)
    (sites : List (Fin tr.before.size)) (alias port : Nat → Nat) :=
  bind port (group alias (sites.map (scalar tr entries a)))

variable {sites : List (Fin tr.before.size)} {alias port : Nat → Nat}

theorem allocated (ok : SccProjection.Local.check tr) (live : Registered tr entries)
    (slots : ∀ e ∈ entries, port (alias e.2) < q.graph.size) :
    Inside q (receiver tr entries a sites alias port) := by
  intro x mem
  simp only [receiver, bind, group, List.mem_map, compactIds_mem,
    List.mem_flatMap] at mem
  obtain ⟨_, ⟨_, ⟨i, _, rfl⟩, x, hx, rfl⟩, rfl⟩ := mem
  obtain ⟨s, here, _⟩ := (ids_mem (SccProjection.Local.accepts ok) live i x).mp hx
  exact slots (s,x) here

/-- Exact comparison with rereading every requested vertex in the original
graph. Both variable and constant contributions survive grouping, SCC
compression, aliases, and the singleton fast path at scheme instantiation. -/
theorem instantiated (ok : SccProjection.Local.check tr) (live : Registered tr entries)
    (size : a.size = tr.before.size) (seeded : Seeded tr a)
    (bounds : Bounded q.graph) (slots : ∀ e ∈ entries, port (alias e.2) < q.graph.size)
    (sites : List (Fin tr.before.size)) (ξ : ι → Fresh.Base) (t : Tag) :
    Denotes (reopen q (receiver tr entries a sites alias port)) ξ t ↔
    ∃ i ∈ sites, Original tr entries a i (value q ξ t ∘ port ∘ alias) t := by
  rw [reopened bounds (allocated ok live slots), receiver, bound, group_exact]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨i, m, rfl⟩, h⟩
    exact ⟨i, m, (projected ok live size seeded i _ t).mp h⟩
  · rintro ⟨i, m, h⟩
    exact ⟨_, ⟨i, m, rfl⟩, (projected ok live size seeded i _ t).mpr h⟩

/-- The unique scalar key fixes all associated outputs including the
selected effect row, for an arbitrary dictionary table. -/
theorem dispatch {α : Type} (lookup : Fresh.Base → α)
    (ok : SccProjection.Local.check tr) (live : Registered tr entries)
    (size : a.size = tr.before.size) (seeded : Seeded tr a)
    (bounds : Bounded q.graph) (slots : ∀ e ∈ entries, port (alias e.2) < q.graph.size)
    (sites : List (Fin tr.before.size)) {ξ : ι → Fresh.Base} {actual picked : Fresh.Base}
    (admit : Admissible q.cap ξ)
    (fixed : Fixed (reopen q (receiver tr entries a sites alias port)) picked)
    (source : ∀ t, (∃ i ∈ sites, Original tr entries a i (value q ξ t ∘ port ∘ alias) t)
      ↔ (atom actual).Has t) : lookup actual = lookup picked := by
  have caps (d : Input) : (reopen q d).cap = q.cap := by
    rw [reopen]
    split
    · split <;> rfl
    · rfl
  exact select lookup (by rwa [caps]) fixed fun t =>
    (instantiated ok live size seeded bounds slots sites ξ t).trans (source t)

end Yulang.UnifiedInference.AssociatedBounds.RoleReceiver
