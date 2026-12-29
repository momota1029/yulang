import Yulang.ClosureFolds

/-!
# Copies of callable snapshots across mutable cells (§3c.6)

The graph has one node per table (including aliases). A directed edge
from a destination to a source means the whole source packet can be
installed there. A fresh wrapper has its own tag. Its lexical references
to unrelated tables are part of its payload.

We are given the direct sites and the copy graph of a finite region.
Reachability describes the least solution to these inclusions. It does
not claim that every path in the graph is a feasible program execution.
-/
namespace Yulang.ClosureCopies

open ClosureFolds

abbrev Graph := List (Nat × List Nat × List Nat)

def direct (g : Graph) (i : Nat) : List Nat :=
  g.flatMap fun (k, tags, _) => if k = i then tags else []

def feeds (g : Graph) (i : Nat) : List Nat :=
  g.flatMap fun (k, _, links) => if k = i then links else []

inductive Reach (g : Graph) (root : Nat) : Nat → Prop where
  | here : Reach g root root
  | step {i j} : Reach g root i → j ∈ feeds g i → Reach g root j

def Possible (g : Graph) (root tag : Nat) : Prop :=
  ∃ i, Reach g root i ∧ tag ∈ direct g i

variable {g : Graph} {root : Nat} {E F : Type}

theorem Reach.trans {i j} (a : Reach g root i) (b : Reach g i j) : Reach g root j := by
  induction b with
  | here => exact a
  | step _ edge ih => exact .step ih edge

theorem Possible.copy {i t} (edge : i ∈ feeds g root) (h : Possible g i t) :
    Possible g root t := by
  obtain ⟨j, p, atSite⟩ := h
  exact ⟨j, Reach.trans (.step .here edge) p, atSite⟩

/-- A mutable cell may start or be reset at a direct site, capture the
previous value, or take a snapshot of another cell. -/
inductive Stored (g : Graph) : Nat → Packet E → Prop where
  | fresh {i t} (v : E) : t ∈ direct g i → Stored g i (.leaf t v)
  | wrap {i t p} (v : E) : t ∈ direct g i → Stored g i p → Stored g i (.wrap t v p)
  | copy {i j p} : j ∈ feeds g i → Stored g j p → Stored g i p

theorem Stored.possible {p : Packet E} (h : Stored g root p) : ∀ t ∈ sites p, Possible g root t := by
  induction h with
  | fresh _ atSite =>
    simpa [sites] using (show Possible g _ _ from ⟨_, .here, atSite⟩)
  | wrap _ atSite _ ih =>
    simp only [sites, List.mem_cons]
    rintro t (rfl | inside)
    · exact ⟨_, .here, atSite⟩
    · exact ih t inside
  | copy edge _ ih => exact fun t inside => (ih t inside).copy edge

theorem Reach.transport {i} {p : Packet E} (path : Reach g root i) (h : Stored g i p) :
    Stored g root p := by
  induction path with
  | here => exact h
  | step _ edge ih => exact ih (.copy edge h)

theorem necessary {t} (h : Possible g root t) : Stored g root (.leaf t ()) := by
  obtain ⟨i, path, localTag⟩ := h
  exact path.transport (.fresh () localTag)

theorem least (table : List Nat) (code : Code Unit F) :
    (∀ p, Stored g root p → dispatch code table p = some (value code p)) ↔
      ∀ t, Possible g root t → t ∈ table := by
  simp only [dispatch_iff]
  exact ⟨fun all _ h => all _ (necessary h) (by simp [sites]),
    fun h p ok _ member => h _ (ok.possible _ member)⟩

namespace Replay

/-- Every new node must be justified by an edge from an earlier node. -/
def explain (g : Graph) (seen : List Nat) : List Nat → Bool
  | [] => true
  | i :: rest => seen.any (fun j => i ∈ feeds g j) && explain g (i :: seen) rest

def closed (g : Graph) (visited : List Nat) : Bool :=
  visited.all fun i => (feeds g i).all (· ∈ visited)

def check (g : Graph) (root : Nat) (later table : List Nat) : Bool :=
  explain g [root] later && closed g (root :: later) &&
    ClosureFolds.Replay.check (direct g root) (later.map (direct g)) table

theorem explained {seen later}
    (prior : ∀ i ∈ seen, Reach g root i) (h : explain g seen later = true) :
    ∀ i ∈ later, Reach g root i := by
  induction later generalizing seen with
  | nil => simp
  | cons i rest ih =>
    simp only [explain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨j, visited, edge⟩, ok⟩ := h
    have r : Reach g root i := .step (prior _ visited) edge
    have extend : ∀ k ∈ i :: seen, Reach g root k := List.forall_mem_cons.mpr ⟨r, prior⟩
    exact List.forall_mem_cons.mpr ⟨r, ih extend ok⟩

theorem paths {later} (h : explain g [root] later = true)
    (c : closed g (root :: later) = true) (i : Nat) :
    i ∈ root :: later ↔ Reach g root i := by
  constructor
  · have prior : ∀ j ∈ [root], Reach g root j := by simp [Reach.here]
    exact List.forall_mem_cons.mpr ⟨.here, explained prior h⟩ i
  · simp only [closed, List.all_eq_true, decide_eq_true_eq] at c
    intro p
    induction p with
    | here => simp
    | step _ edge ih => exact c _ ih _ edge

theorem exact {later table} (h : check g root later table = true) (tag : Nat) :
    tag ∈ table ↔ Possible g root tag := by
  simp only [check, Bool.and_eq_true, ClosureFolds.Replay.exact] at h
  obtain ⟨⟨ok, cover⟩, left, right⟩ := h
  have eq : tag ∈ table ↔ tag ∈ (root :: later).flatMap (direct g) := by
    simpa only [List.flatMap_def, List.map_cons, List.flatten_cons] using
      (show tag ∈ table ↔ tag ∈ direct g root ++ (later.map (direct g)).flatten from
        ⟨fun z => right z, fun z => left z⟩)
  simp only [eq, List.mem_flatMap, paths ok cover, Possible]

theorem dispatch_saved {later table} (h : check g root later table = true)
    (code : Code E F) {p : Packet E} (saved : Stored g root p) :
    dispatch code table p = some (value code p) := by
  rw [dispatch_iff]
  exact fun {t} inside => (exact h t).mpr (saved.possible _ inside)

end Replay
end Yulang.ClosureCopies
