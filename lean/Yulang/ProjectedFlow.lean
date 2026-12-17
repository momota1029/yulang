import Yulang.PropagationReplay
import Yulang.OriginProjection
import Yulang.RemovedKeys

/-!
Joint check of a propagation pass and all its observed symbolic rows.
Concrete operations are read at the requested row, open origins at the
representative of its inclusion component. Only the latter view can be
condensed. There is no caller-supplied intermediate per-signature row of
visible keys. Payloads, conditional call plans and the eventual presentation
of schemes are outside this check.
-/
namespace Yulang.ProjectedFlow
open PropagationReplay (Stamp Conversion Edge Exposed)
open VisitIndex (RawReach)
open BoundaryCut (Rows)
open SchemeRow (Key)
open ExitTable (Write Cell Contracts)

structure Pass where
  incoming : Rows
  next : Rows
  handled : List Stamp
  conversions : List Conversion
  writes : List Write
  cells : List Cell
  contracts : Contracts
  seeds : List Stamp
  order : List Stamp
  visible : List Stamp
  exits : List (Option (List Nat))

abbrev Return := Nat × Bool × List Nat × List RemovedKeys.Probe × List Key

structure View where
  row : Nat
  root : Nat
  rows : Rows
  tails : Rows
  forwarded : Rows
  region : List Nat
  original : List Nat
  ops : List Key
  returns : List Return

private def reverseEdges (a b : Rows) :=
  a.all fun (j, xs) => xs.all fun i => (BoundaryCut.row b i).contains j

-- Both directions, so that no extra edge can be used in a subtraction test.
def transpose (a b : Rows) := reverseEdges a b && reverseEdges b a

private theorem contains {a : Rows} {i j : Nat} (mem : i ∈ BoundaryCut.row a j) :
    ∃ xs, (j,xs) ∈ a ∧ i ∈ xs := by
  unfold BoundaryCut.row at mem
  cases found : a.lookup j with
  | none => simp [found] at mem
  | some xs =>
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨xs, List.mem_iff_append.mpr ⟨before, after, eq⟩, by simpa [found] using mem⟩

theorem transpose_iff {a b : Rows} (ok : transpose a b = true) (i j : Nat) :
    j ∈ BoundaryCut.row b i ↔ ∃ xs, (j, xs) ∈ a ∧ i ∈ xs := by
  simp only [transpose, reverseEdges, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem] at ok
  constructor
  · intro mem
    obtain ⟨ys, seen, inY⟩ := contains mem
    exact contains (ok.2 _ seen _ inY)
  · rintro ⟨_, seen, inX⟩
    exact ok.1 _ seen _ inX

def keys (visible : List Stamp) (row : Nat) :=
  visible.filterMap fun (i, k) => if i == row then some k else none

private def mode (r : Return) : SchemeRow.Mode := (r.1, r.2.1, r.2.2.1)

private def removal (p : Pass) (to : Nat) : Return → Bool
  | (_, true, _, tests, removed) => tests.isEmpty && removed.isEmpty
  | (i, false, _, tests, removed) =>
    RemovedKeys.check i to p.next p.handled p.cells p.contracts tests removed

/-- Keep all buckets here. A tail outside the observed region might have
been lost if an alias or a collapsed SCC was indexed incorrectly. -/
def registered (v : View) := v.tails.flatMap Prod.snd

def sources (incoming : Rows) (visible : List Stamp) (v : View) :=
  SchemeRow.check v.row v.root v.rows v.tails v.forwarded v.region (keys visible v.row)
    v.ops (v.returns.map mode) &&
  OriginProjection.check v.row incoming (registered v) v.original (v.returns.map mode)

def verifyView (p : Pass) (v : View) :=
  sources p.incoming p.visible v && v.returns.all (removal p v.row)

/-- The early return of propagate leaves no concrete operations or
candidates to erase. The original inclusion edges still matter. -/
def idle (incoming : Rows) (v : View) :=
  sources incoming [] v && v.ops.isEmpty &&
    v.returns.all (fun (_, _, _, tests, ks) => tests.isEmpty && ks.isEmpty)

def verifyPass (p : Pass) :=
  transpose p.incoming p.next &&
  PropagationReplay.check p.incoming p.handled p.conversions p.writes p.cells p.contracts
    p.seeds p.order p.visible p.exits

def check (p : Pass) (views : List View) := verifyPass p && views.all (verifyView p)

def Reached (p : Pass) :=
  RawReach p.seeds (Edge p.incoming p.handled p.conversions p.writes p.contracts)

def Emits (p : Pass) (s : Stamp) := Reached p s ∧ Exposed p.writes p.contracts p.handled s

def Origin (v : View) (src : Nat) (forward : Bool) : Prop :=
  (∃ i, SchemeRow.Path (SchemeRow.Edge v.rows) i v.root ∧ SchemeRow.Tail v.tails i src) ∧
    (forward = true ↔ SchemeRow.Path (SchemeRow.Edge v.forwarded) src v.row)

def Erased (p : Pass) (src to : Nat) (forward : Bool) (k : Key) : Prop :=
  forward = false ∧ RemovedKeys.Eligible src p.handled p.contracts k ∧
    ¬RemovedKeys.Reaches src to p.next p.handled p.cells p.contracts k

variable {p : Pass} {views : List View} {v : View}

theorem pass_of_check (h : check p views = true) :
    (∀ i j, j ∈ BoundaryCut.row p.next i ↔ ∃ xs, (j,xs) ∈ p.incoming ∧ i ∈ xs) ∧
    (∀ t, t ∈ p.order ↔ Reached p t) ∧ (∀ t, t ∈ p.visible ↔ Emits p t) ∧
    p.visible.Nodup := by
  obtain ⟨⟨tr, valid⟩, _⟩ := by simpa only [check, verifyPass, Bool.and_eq_true] using h
  obtain ⟨seen, exposed, nd, _⟩ := PropagationReplay.exact_of_check valid
  exact ⟨transpose_iff tr, seen, exposed, nd⟩

def Original (incoming : Rows) (v : View) (i : Nat) (b : Bool) :=
  i ∈ registered v ∧ SchemeRow.Path (SchemeRow.Edge incoming) i v.row ∧
  (b = true ↔ SchemeRow.Path (SchemeRow.Edge v.forwarded) i v.row)

theorem original_iff {incoming : Rows} {visible : List Stamp} (h : sources incoming visible v = true)
    (i : Nat) (b : Bool) :
    (∃ walk probes ks, (i,b,walk,probes,ks) ∈ v.returns) ↔ Original incoming v i b := by
  obtain ⟨view, raw⟩ := Bool.and_eq_true_iff.mp h
  rw [Original, ← OriginProjection.exact_of_checks raw view i b]
  constructor
  · rintro ⟨walk, tests, ks, has⟩
    exact ⟨walk, List.mem_map.mpr ⟨(i, b, walk, tests, ks), has, rfl⟩⟩
  · rintro ⟨walk, has⟩
    obtain ⟨⟨j, c, path, tests, ks⟩, atRow, eq⟩ := List.mem_map.mp has
    cases eq
    exact ⟨_, _, _, atRow⟩

theorem idle_iff {incoming : Rows} (h : idle incoming v = true) :
    v.ops = [] ∧
    (∀ i b, (∃ walk probes ks, (i,b,walk,probes,ks) ∈ v.returns) ↔ Original incoming v i b) ∧
    (∀ i b walk probes ks, (i,b,walk,probes,ks) ∈ v.returns → ks = []) := by
  simp only [idle, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  exact ⟨h.1.2, original_iff h.1.1, fun _ _ _ _ _ item => (h.2 _ item).2⟩

/-- Both inclusions, also for cycles, multiple owners and operations
which can appear at the same row via a conversion. -/
theorem exact_of_check (h : check p views = true) (mem : v ∈ views) :
    (∀ k, k ∈ v.ops ↔ Emits p (v.row, k)) ∧
    (∀ i b, (∃ walk probes ks, (i, b, walk, probes, ks) ∈ v.returns) ↔ Origin v i b) ∧
    (∀ i b walk probes ks, (i, b, walk, probes, ks) ∈ v.returns →
      ∀ k, k ∈ ks ↔ Erased p i v.row b k) := by
  obtain ⟨view, removed⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 v mem)
  obtain ⟨current, raw⟩ := Bool.and_eq_true_iff.mp view
  have keysAt := (SchemeRow.exact_of_check current).1
  refine ⟨fun k => ?_, fun i b => ?_, ?_⟩
  · rw [keysAt, ← (pass_of_check h).2.2.1]
    simp [keys, List.mem_filterMap]
  · rw [original_iff view, Original, Origin,
      OriginProjection.projection_iff raw current, and_assoc]
  · intro i b walk probes ks has k
    have probe := List.all_eq_true.mp removed _ has
    cases b
    · simpa [Erased] using RemovedKeys.exact_of_check probe k
    · simp [removal] at probe
      simp [Erased, probe.2]

end Yulang.ProjectedFlow
