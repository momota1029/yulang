import Yulang.RustPartition

/-!
# Changing the graph after selecting methods

One entry is recorded per site, even when a caller has many sites. The
selection is made on the original graph. A hit appends one call, a miss
is carried to the next round. These results hold for *every* selection
of existing callees. No correctness of lookup or progress is assumed.
-/
namespace Yulang.UnifiedInference.SccProjection.MethodWave

open Publication (Ready)
open Partition (Output Verified)

structure Site where
  caller : Nat
  callee : Option Nat

def pending (ss : List Site) := ss.map Site.caller

def remaining (ss : List Site) :=
  (ss.filter fun s => s.callee.isNone).map Site.caller

def legal (g : Graph) (ss : List Site) :=
  ∀ s ∈ ss, s.caller < g.size ∧ ∀ j ∈ s.callee, j < g.size

def applyOne (g : Graph) (s : Site) : Graph :=
  match s.callee with
  | none => g
  | some j => g.modify s.caller (· ++ [j])

def applyAll (g : Graph) (ss : List Site) := ss.foldl applyOne g

variable {g f : Graph} {i j : Nat} {ss : List Site} {p r : List Nat} {s : Site}

@[simp] theorem size_one (g : Graph) (s : Site) : (applyOne g s).size = g.size := by
  unfold applyOne; split <;> simp

@[simp] theorem size (g : Graph) (ss : List Site) : (applyAll g ss).size = g.size := by
  induction ss generalizing g with
  | nil => rfl
  | cons s rest ih => exact (ih (applyOne g s)).trans (size_one g s)

def added (ss : List Site) (i : Nat) :=
  ss.filterMap fun s => if s.caller = i then s.callee else none

theorem changes (ok : legal g ss) (i : Nat) :
    next (applyAll g ss) i = next g i ++ added ss i := by
  induction ss generalizing g with
  | nil => simp [applyAll,added]
  | cons s rest ih =>
    have start := (ok _ (.head _)).1
    have after : legal (applyOne g s) rest := by
      intro t mem
      simpa using ok t (.tail _ mem)
    change next (applyAll (applyOne g s) rest) i = _
    rw [ih after]
    rcases s with ⟨src,_|dst⟩
    · simp [applyOne,added]
    · change src < g.size at start
      by_cases same : src = i
      · subst i
        simp [applyOne,added,next,Array.getElem?_modify] <;> simp [start]
      · simp [applyOne,added,next,same,Array.getElem?_modify]

theorem current (ok : legal g ss) (h : i ∈ pending ss) : i < g.size := by
  obtain ⟨_,here,rfl⟩ := List.mem_map.mp h
  exact (ok _ here).1

theorem remains : remaining ss ⊆ pending ss := by
  intro u found
  obtain ⟨s,member,rfl⟩ := List.mem_map.mp found
  exact List.mem_map.mpr ⟨_,(List.mem_filter.mp member).1,rfl⟩

theorem bounded (ok : legal g ss) (valid : Bounded g) : Bounded (applyAll g ss) := by
  intro u v edge
  rw [changes ok] at edge
  rw [size]
  rcases List.mem_append.mp edge with old|new
  · exact valid old
  obtain ⟨s,mem,addedHere⟩ := List.mem_filterMap.mp new
  split at addedHere
  · exact (ok _ mem).2 _ addedHere
  · contradiction

theorem retained (ok : legal g ss) (absent : i ∉ pending ss) :
    next (applyAll g ss) i = next g i := by
  rw [changes ok]
  have empty : added ss i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨s,mem,eq⟩ := List.mem_filterMap.mp h
    split at eq
    · exact absent (List.mem_map.mpr ⟨s,mem,by assumption⟩)
    · contradiction
  simp [empty]

/-- An extensional description composes across any number of waves. -/
structure Later (g : Graph) (p : List Nat) (f : Graph) (r : List Nat) : Prop where
  size : f.size = g.size
  subset : r ⊆ p
  same : ∀ i, i ∉ p → next f i = next g i

theorem wave (ok : legal g ss) :
    Later g (pending ss) (applyAll g ss) (remaining ss) :=
  ⟨size _ _,remains,fun _ absent => retained ok absent⟩

theorem Later.trans {f' : Graph} {r' : List Nat} (before : Later g p f r)
    (after : Later f r f' r') : Later g p f' r' :=
  ⟨after.size.trans before.size,List.Subset.trans after.subset before.subset,
    fun i absent => (after.same _ (fun e => absent (before.subset e))).trans
      (before.same i absent)⟩

end Yulang.UnifiedInference.SccProjection.MethodWave
