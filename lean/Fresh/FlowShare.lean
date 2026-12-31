import Fresh.FlowBatch

/-!
# One lane per distinct input component

Two inputs in a strongly connected component reach the same vertices.
Share the input bit and read it at each original output coordinate.
The choice and order of representatives are immaterial. The counter
follows FlowBatch and charges edge transfers, excluding index operations.
-/

namespace Fresh.FlowShare
open Mono (Index)

/-- Slots contain actual input vertices. The component key used for
lookup need not itself be a vertex of that component. -/
structure Lanes where
  inputs : List Nat
  byKey : Index Nat

structure Represents (key : Nat → Nat) (xs : List Nat) (s : Lanes) : Prop where
  subset : s.inputs ⊆ xs
  unique : (s.inputs.map key).Nodup
  miss : ∀ c, s.byKey.read c = none ↔ c ∉ xs.map key
  hit : ∀ c i, s.byKey.read c = some i → i ∈ s.inputs ∧ key i = c

def group (key : Nat → Nat) : List Nat → Lanes
  | [] => ⟨[], .empty⟩
  | x :: xs =>
    let s := group key xs
    match s.byKey.read (key x) with
    | some _ => s
    | none => ⟨x :: s.inputs, s.byKey.write (key x) x⟩

variable {key : Nat → Nat} {xs : List Nat} {s : Lanes}

theorem group_exact (key : Nat → Nat) (xs : List Nat) : Represents key xs (group key xs) := by
  induction xs with
  | nil => constructor <;> simp [group]
  | cons x xs ih =>
    rw [group]
    split
    · rename_i i hit
      have old := ih.hit _ _ hit
      have present : key x ∈ xs.map key := List.mem_map.mpr ⟨i, ih.subset old.1, old.2⟩
      refine ⟨fun _ m => .tail _ (ih.subset m), ih.unique, ?_, ih.hit⟩
      intro c
      rw [ih.miss, List.map_cons, List.mem_cons]
      exact ⟨fun h => not_or_intro (fun eq => h (eq ▸ present)) h,
        fun h m => h (.inr m)⟩
    · rename_i absent
      have fresh := (ih.miss _).mp absent
      refine ⟨List.cons_subset_cons _ ih.subset, ?_, ?_, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun m => fresh (List.map_subset key ih.subset m), ih.unique⟩
      · intro c
        simp only [Index.read_write, List.map_cons, List.mem_cons]
        split <;> simp [*, ih.miss]
      · intro c j
        simp only [Index.read_write]
        split
        · rintro h
          cases h
          exact ⟨.head _, by symm; assumption⟩
        · intro h
          have old := ih.hit _ _ h
          exact ⟨.tail _ old.1, old.2⟩

theorem Represents.find (h : Represents key xs s) {i : Nat} (hi : i ∈ xs) :
    ∃ j ∈ s.inputs, s.byKey.read (key i) = some j ∧ key j = key i := by
  cases e : s.byKey.read (key i) with
  | none => exact False.elim ((h.miss _).mp e (List.mem_map_of_mem hi))
  | some j =>
    have hit := h.hit _ _ e
    exact ⟨j, hit.1, rfl, hit.2⟩

/-- The count is a specification. Grouping does not run eraseDups. -/
def distinct (key : Nat → Nat) (xs : List Nat) := (xs.map key).eraseDups.length

theorem Represents.count (h : Represents key xs s) : s.inputs.length = distinct key xs := by
  rw [← List.length_map (f := key), distinct]
  apply Nat.le_antisymm
  · exact Interval.count_subset h.unique
      (fun _ m => List.mem_eraseDups.mpr (List.map_subset key h.subset m))
  · apply Interval.count_subset (Interval.Scc.Program.distinct (fun _ => 1) _).1
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    obtain ⟨j, hj, _, same⟩ := h.find hi
    exact List.mem_map.mpr ⟨j, hj, same⟩

theorem distinct_le (key : Nat → Nat) (xs : List Nat) : distinct key xs ≤ xs.length := by
  have h := group_exact key xs
  have bound := Interval.count_subset h.unique (List.map_subset key h.subset)
  simpa only [List.length_map, h.count] using bound

private def active : List Nat → Index Unit
  | [] => .empty
  | x :: xs => (active xs).write x ()

private theorem active_exact (xs : List Nat) (i : Nat) :
    ((active xs).read i).isSome ↔ i ∈ xs := by
  induction xs with
  | nil => simp [active]
  | cons x xs ih =>
    rw [active, Index.read_write, List.mem_cons]
    split <;> simp [*]

open Components (Graph Path)
open FlowBits (Plan)
open FlowBatch (Copies groups chunks crossing partition selected split prior transfers)
open Interval.UnionFlow (pops System batch)

variable {g : Graph} {p : Plan}

/-- Two vertices have identical profiles over *all* destinations exactly
when they are in the same input component. The reverse implication only
requires checking the two original vertices as possible destinations. -/
theorem indistinguishable (ok : FlowBits.Valid p g) (i j : Nat) :
    p.rep i = p.rep j ↔ ∀ z, Path g i z ↔ Path g j z := by
  rw [ok.same]
  exact ⟨fun ⟨ij, ji⟩ _ => ⟨ji.trans, ij.trans⟩,
    fun h => ⟨(h j).mpr .refl, (h i).mp .refl⟩⟩

/-- Minimality among representations that recover a bit from a source
label and an arbitrary destination. If the destinations are restricted
in advance, additional sharing might be possible. -/
theorem minimal (ok : FlowBits.Valid p g) (xs : List Nat) (label : Nat → Nat)
    (read : Nat → Nat → Bool)
    (exact : ∀ i ∈ xs, ∀ j, read (label i) j ↔ Path g i j) :
    distinct p.rep xs ≤ distinct label xs := by
  have h := group_exact label xs
  rw [← h.count, ← List.length_map (f := p.rep)]
  apply Interval.count_subset (Interval.Scc.Program.distinct (fun _ => 1) _).1
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
  obtain ⟨j, hj, _, same⟩ := h.find hi
  refine List.mem_map.mpr ⟨j, hj, (indistinguishable ok j i).mpr ?_⟩
  intro z
  rw [← exact i hi z, ← exact j (h.subset hj) z, same]

/-- Gate the lookup by the original inputs. In particular a vertex absent
from this batch receives no bit, even when it shares a source component. -/
def sweep (p : Plan) (xs : List Nat) (s : Lanes) (setup : Nat) : Copies :=
  let domain := active xs
  let (table, cost) := groups p (chunks s.inputs)
  let test := fun i j =>
    (domain.read i).isSome &&
      match s.byKey.read (p.rep i) with
      | none => false
      | some src => FlowBatch.link p table src j
  ⟨test, cost, setup⟩

/-- Use any valid SCC keys and any order of their representatives.
Only the input changes. Every output is still queried at its own vertex. -/
theorem sweep_exact (ok : FlowBits.Valid p g) (h : Represents p.rep xs s)
    (setup i j : Nat) : (sweep p xs s setup).test i j ↔ i ∈ xs ∧ Path g i j := by
  simp only [sweep, Bool.and_eq_true, active_exact]
  apply and_congr_right
  intro hi
  obtain ⟨src, mem, hit, same⟩ := h.find hi
  obtain ⟨flat, _, short⟩ := partition s.inputs
  simp only [hit, selected ok _ short, flat, mem, true_and]
  obtain ⟨forward, back⟩ := (ok.same src i).mp same
  exact ⟨fun path => back.trans path, fun path => forward.trans path⟩

theorem sweep_cost (h : Represents p.rep xs s) (setup : Nat) :
    (sweep p xs s setup).cost = FlowBatch.passes (distinct p.rep xs) * p.edges.length := by
  simp only [sweep, transfers, (partition s.inputs).2.1, h.count]

/-- Group only the packed remainder, using the very same condensation
as the transfer pass. No SCC index is built for an empty remainder. -/
def packed (g : Graph) (xs : List Nat) : Copies :=
  if xs = [] then ⟨fun _ _ => false, 0, 0⟩
  else
    let data := FlowComponents.compute g
    let q := FlowBits.fromState g data.1
    sweep q xs (group q.rep xs) data.2

def components (g : Graph) (xs : List Nat) := distinct (FlowBits.plan g).rep xs

theorem pack_exact (g : Graph) (xs : List Nat) :
    (∀ i j, (packed g xs).test i j ↔ i ∈ xs ∧ Path g i j) ∧
    (packed g xs).cost = FlowBatch.passes (components g xs) * crossing g := by
  unfold packed
  split
  · rename_i e
    simp [e, components, distinct, FlowBatch.passes]
  · have h := group_exact (FlowBits.plan g).rep xs
    exact ⟨sweep_exact (FlowBits.planned g) h _, sweep_cost (p := FlowBits.plan g) h _⟩

theorem pack_setup (g : Graph) (xs : List Nat) :
    (packed g xs).setup = (FlowBatch.packed g xs).setup := by
  unfold packed FlowBatch.packed
  split <;> rfl

theorem pack_le (g : Graph) (xs : List Nat) :
    (packed g xs).cost ≤ (FlowBatch.packed g xs).cost := by
  rw [(pack_exact g xs).2, (FlowBatch.pack_exact g xs).2]
  apply Nat.mul_le_mul_right
  have := distinct_le (FlowBits.plan g).rep xs
  unfold FlowBatch.passes components
  omega

/-- When at most one word remains, the ordinary packed path has the
same transfer count. It can skip grouping as well as extra indexing. -/
theorem short_cost (g : Graph) (xs : List Nat) (short : xs.length ≤ 64) :
    (packed g xs).cost = (FlowBatch.packed g xs).cost := by
  rw [(pack_exact g xs).2, (FlowBatch.pack_exact g xs).2]
  congr 1
  cases xs with
  | nil => rfl
  | cons x xs =>
    let rep := (FlowBits.plan g).rep
    have lo := List.length_pos_of_mem (List.mem_eraseDups.mpr
      (List.mem_map_of_mem (f := rep) (List.mem_cons_self (a := x) (l := xs))))
    have hi := distinct_le rep (x :: xs)
    change 0 < components g (x :: xs) at lo
    change components g (x :: xs) ≤ _ at hi
    unfold FlowBatch.passes
    omega

/-- An arbitrarily large nonempty batch in one component pays exactly
one sweep, even in the presence of outgoing edges. -/
theorem single_sweep (g : Graph) (xs : List Nat) (i : Nat) (mem : i ∈ xs)
    (same : ∀ x ∈ xs, Path g i x ∧ Path g x i) :
    (packed g xs).cost = crossing g := by
  let rep := (FlowBits.plan g).rep
  have sub : (xs.map rep).eraseDups ⊆ [rep i] := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hc)
    exact List.mem_singleton.mpr (((FlowBits.planned g).same i x).mpr (same x hx)).symm
  have small := Interval.count_subset (Interval.Scc.Program.distinct (fun _ => 1) _).1 sub
  have large := List.length_pos_of_mem
    (List.mem_eraseDups.mpr (List.mem_map_of_mem (f := rep) mem))
  have one : components g xs = 1 := Nat.le_antisymm small large
  rw [(pack_exact g xs).2, one, show FlowBatch.passes 1 = 1 from rfl, Nat.one_mul]

def copies (g : Graph) (xs : List Nat) : Copies :=
  let s := split g xs g.length
  let tail := packed g s.rest
  ⟨fun i j => prior s.done i j || tail.test i j, pops s.done + tail.cost, tail.setup⟩

theorem exact_copy (g : Graph) (xs : List Nat) (i j : Nat) :
    (copies g xs).test i j = (FlowBatch.copies g xs).test i j := by
  simp only [copies, FlowBatch.copies]
  congr 1
  apply Bool.eq_iff_iff.mpr
  exact ((pack_exact ..).1 i j).trans ((FlowBatch.pack_exact ..).1 i j).symm

theorem profiles (g : Graph) (xs : List Nat) (queries : List (Nat × Nat)) :
    queries.map (fun q => (copies g xs).test q.1 q.2) =
      queries.map (fun q => prior (FlowBatch.individual g xs) q.1 q.2) := by
  simp only [exact_copy, FlowBatch.exact_copy]

theorem copy_cost (g : Graph) (xs : List Nat) :
    let s := split g xs g.length
    (copies g xs).cost = pops s.done + FlowBatch.passes (components g s.rest) * crossing g := by
  simp only [copies, (pack_exact ..).2]

theorem no_worse (g : Graph) (xs : List Nat) :
    (copies g xs).cost ≤ (FlowBatch.copies g xs).cost ∧
    (copies g xs).setup = (FlowBatch.copies g xs).setup :=
  ⟨Nat.add_le_add_left (pack_le _ _) _, pack_setup _ _⟩

variable {α : Type} [DecidableEq α]

def solve (as : List α) (sys : System α) (xs : List Nat) : FlowBatch.Solved α :=
  ⟨batch as sys [], copies sys.edges xs⟩

theorem projected (as : List α) (sys : System α) (xs : List Nat) (i j : Nat) :
    FlowBatch.scheme (solve as sys xs) i j = (batch as sys xs).scheme i j := by
  rw [← FlowBatch.projected]
  simp only [FlowBatch.scheme, solve, FlowBatch.solve, exact_copy]

theorem checked (as : List α) (sys : System α) (xs : List Nat) :
    (solve as sys xs).rows.check sys = (batch as sys xs).check sys := rfl

theorem charged_le (as : List α) (sys : System α) (xs : List Nat) :
    FlowBatch.charged (solve as sys xs) ≤ FlowBatch.charged (FlowBatch.solve as sys xs) := by
  obtain ⟨le, eq⟩ := no_worse sys.edges xs
  simp only [FlowBatch.charged, FlowBatch.work, solve, FlowBatch.solve, eq]
  omega

theorem total_reduced (as : List α) (sys : System α) (xs : List Nat) :
    let g := sys.edges
    let rest := (split g xs g.length).rest
    FlowBatch.charged (solve as sys xs) ≤
      as.length * (sys.seeds.length + sys.bans.length + 2 * g.length) +
      (xs.length + 9 * g.length + FlowBatch.passes (components g rest) * crossing g) := by
  have rows := Interval.UnionFlow.cost as sys []
  rw [List.length_nil, Nat.zero_mul, Nat.add_zero] at rows
  obtain ⟨_, len, cap⟩ := FlowBatch.split_ok sys.edges xs sys.edges.length
  have setup := FlowBatch.setup_bound sys.edges xs
  simp only [FlowBatch.charged, FlowBatch.work, solve, copy_cost, (no_worse ..).2]
  omega

/-- After all links and precision have been resolved, an edgeless
group needs only the per-cell check and reflexive forwarding. -/
theorem isolated (sys : System α) (empty : sys.edges = []) (i j : Nat) (a : α) :
    (Interval.UnionFlow.low sys j a = true ↔ (j, a) ∈ sys.seeds) ∧
    (Interval.UnionFlow.high sys i a = true ↔ (i, a) ∉ sys.bans) ∧
    (Path sys.edges i j ↔ i = j) := by
  have path (x y : Nat) : Path sys.edges x y ↔ x = y := by
    rw [empty]
    constructor
    · intro h
      cases h with
      | refl => rfl
      | next _ e => simp at e
    · rintro rfl
      exact .refl
  rw [Interval.UnionFlow.low_eq, Interval.UnionFlow.high_eq]
  simp [path]
  exact ⟨fun h hit => h i hit rfl, fun h _ hit eq => h (eq ▸ hit)⟩

end Fresh.FlowShare
