import Yulang.SccRegion

/-! Index declarations once by their representatives. A read only
enumerates buckets along the requested region. The permutation theorem
retains payload multiplicity, including repeated names and distinct
inputs that share a representative. -/
namespace Yulang.UnifiedInference.SccProjection.Region

variable {t : Trace} {β : Type}

theorem bounds (ok : t.accepts) : Bounded t.after ∧
    t.after.size = t.before.size ∧ ∀ i : Fin t.before.size, t.root i < t.after.size := by
  simp only [Trace.accepts, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨size, roots⟩, valid⟩, _⟩, _⟩, after⟩, _⟩ := ok
  refine ⟨?_, size, ?_⟩
  · intro i j edge
    have hi := source_lt edge
    rw [next, Array.getElem?_eq_getElem hi] at edge
    rw [size]
    exact of_decide_eq_true (List.all_eq_true.mp (Array.all_eq_true.mp after i hi) j edge)
  · intro i
    have hi : i.val < t.roots.size := roots.symm ▸ i.isLt
    rw [Trace.root, Array.getElem?_eq_getElem hi, size]
    exact of_decide_eq_true (Array.all_eq_true.mp valid _ hi)

def region (t : Trace) (i : Fin t.before.size) := visit t.after (t.root i)

theorem region_ok (ok : t.accepts) (i : Fin t.before.size) :
    Correct t.after (t.root i) :=
  correct (bounds ok).1 ((bounds ok).2.2 i)

theorem reaches (ok : t.accepts) (i : Fin t.before.size) (s : Nat) (active : s ∈ t.seeds) :
    t.root s ∈ region t i ↔ Path t.before i s :=
  ((region_ok ok i).exact _).trans (t.paths ok i s active).symm

abbrev Buckets (β : Type) := Std.HashMap Nat (List β)

def get (m : Buckets β) (k : Nat) := m[k]?.getD []

private def add (k : Nat) (x : β) (m : Buckets β) := m.insert k (x :: get m k)

def index (t : Trace) (entries : List (Nat × β)) : Buckets β :=
  entries.foldr (fun e => add (t.root e.1) e.2) ∅

/-- The closure shares the sparse index across arbitrarily many reads. -/
def project (t : Trace) (entries : List (Nat × β)) : Fin t.before.size → List β :=
  let byRoot := index t entries
  fun i => (region t i).flatMap (get byRoot)

private theorem unchanged {ks : List Nat} {k : Nat} (away : k ∉ ks)
    (x : β) (m : Buckets β) :
    ks.flatMap (get (add k x m)) = ks.flatMap (get m) := by
  induction ks with
  | nil => rfl
  | cons j ks ih =>
    simp only [List.mem_cons, not_or] at away
    rw [List.flatMap_cons, List.flatMap_cons, ih away.2]
    simp [add, get, Std.HashMap.getElem?_insert, away.1]

private theorem added {ks : List Nat} {k : Nat} (once : ks.Nodup) (hit : k ∈ ks)
    (x : β) (m : Buckets β) :
    (ks.flatMap (get (add k x m))).Perm (x :: ks.flatMap (get m)) := by
  induction ks with
  | nil => cases hit
  | cons j ks ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    have ⟨away, single⟩ := List.nodup_cons.mp once
    by_cases eq : k = j
    · subst k
      rw [unchanged away]
      simp [get, add]
    · have same : get (add k x m) j = get m j := by
        simp [add, get, Std.HashMap.getElem?_insert, eq]
      rw [same]
      exact ((ih single ((List.mem_cons.mp hit).resolve_left eq)).append_left _).trans
        List.perm_middle

theorem collected (t : Trace) (entries : List (Nat × β)) {ks : List Nat} (once : ks.Nodup) :
    (ks.flatMap (get (index t entries))).Perm
      ((entries.filter fun e => ks.contains (t.root e.1)).map Prod.snd) := by
  induction entries with
  | nil => simp [index, get]
  | cons e entries ih =>
    rw [index, List.foldr_cons, ← index, List.filter_cons]
    split
    · rename_i hit
      rw [List.map_cons]
      exact (added once (List.contains_iff_mem.mp hit) _ _).trans (ih.cons _)
    · rename_i away
      rw [unchanged (mt List.contains_iff_mem.mpr away)]
      exact ih

/-- A registration is at an input that the collapse preserved. Its
payload need not be the input ID. Not all preserved inputs need occur. -/
def Registered (t : Trace) (entries : List (Nat × β)) :=
  ∀ e ∈ entries, e.1 ∈ t.seeds

theorem project_perm (ok : t.accepts) {entries : List (Nat × β)}
    (live : Registered t entries) (i : Fin t.before.size) :
    (project t entries i).Perm
      ((entries.filter fun e => (reachable t.before i).contains e.1).map Prod.snd) := by
  have same : entries.filter (fun e => (region t i).contains (t.root e.1)) =
      entries.filter (fun e => (reachable t.before i).contains e.1) := by
    apply List.filter_congr
    intro e mem
    rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem, mem_reachable]
    exact reaches ok i _ (live e mem)
  rw [← same]
  exact collected t entries (region_ok ok i).once

theorem mem_project (ok : t.accepts) {entries : List (Nat × β)}
    (live : Registered t entries) (i : Fin t.before.size) (x : β) :
    x ∈ project t entries i ↔ ∃ s, (s, x) ∈ entries ∧ Path t.before i s := by
  rw [(project_perm ok live i).mem_iff]
  simp [Std.HashSet.contains_iff_mem, mem_reachable]

theorem project_size (ok : t.accepts) (entries : List (Nat × β)) (i : Fin t.before.size) :
    (project t entries i).length ≤ entries.length := by
  change ((visit t.after (t.root i)).flatMap (get (index t entries))).length ≤ entries.length
  rw [(collected t entries (region_ok ok i).once).length_eq, List.length_map]
  exact List.length_filter_le _ _

/-- Count stack pops, one bucket lookup per first visit, and payload
entries submitted to the next stage. Ignore comparison and hash costs.
The setup is one insertion per registration, once for all reads. -/
def scans (t : Trace) (entries : List (Nat × β)) (i : Fin t.before.size) :=
  pops t.after (t.root i) + (region t i).length + (project t entries i).length

theorem scan_exact (ok : t.accepts) {entries : List (Nat × β)}
    (live : Registered t entries) (i : Fin t.before.size) :
    scans t entries i =
      1 + ((region t i).flatMap (next t.after)).length + (region t i).length +
      (entries.filter fun e => (reachable t.before i).contains e.1).length := by
  rw [scans, (region_ok ok i).count, (project_perm ok live i).length_eq, List.length_map]
  rfl

theorem region_size (ok : t.accepts) (i : Fin t.before.size) :
    (region t i).length ≤ t.after.size := by
  obtain ⟨valid, _, root⟩ := bounds ok
  have walk := region_ok ok i
  have small : region t i ⊆ List.range t.after.size := fun {k} m =>
    List.mem_range.mpr (((walk.exact k).mp m).lt valid (root i))
  exact Nat.le_trans (walk.once.length_le_of_subset small) (Nat.le_of_eq List.length_range)

theorem scan_bound (ok : t.accepts) (entries : List (Nat × β)) (i : Fin t.before.size) :
    scans t entries i ≤ 1 + Local.arcCount t.after + t.after.size + entries.length := by
  obtain ⟨valid, _, root⟩ := bounds ok
  exact Nat.add_le_add (Nat.add_le_add (pop_bound valid (root i)) (region_size ok i))
    (project_size ok _ _)

end Yulang.UnifiedInference.SccProjection.Region
