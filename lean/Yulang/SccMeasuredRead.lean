import Yulang.SccScalarRead
import Yulang.SccKernel
import Yulang.ReachCertificate

/-! Check the results read at one boundary after collapse. A registration
records its original vertex, the actual bucket, and its current public
name. Name aliases need not be identities. A late registration outside
the original seed set requires a second traversal of the uncollapsed
graph. In that case verify the observed agreement or disagreement,
without assuming that collapse preserves the late input. -/
namespace Yulang.UnifiedInference.SccProjection.Measured

open Region
open Yulang.ReachCertificate (Reaches exact_of_check nodup_of_check)

structure Query where
  source : Nat
  registrations : List (Nat × Nat × Nat)
  visited : List Nat
  raw : List Nat
  result : List Nat
  same : Bool

def Query.entries (q : Query) := q.registrations.map fun e => (e.1, e.2.2)

private def names (q : Query) (seen : Nat → Bool) :=
  (q.entries.filter fun e => seen e.1).map Prod.snd

private def readIds (q : Query) (seen : Nat → Bool) := compactIds (names q seen)

/-- Compare by membership and strict order. No sorting is needed during replay. -/
private def matchesIds (q : Query) (seen : Nat → Bool) : Bool :=
  let xs := names q seen
  decide (q.result.Pairwise (· < ·)) && q.result.all xs.contains && xs.all q.result.contains

private theorem matches_iff (q : Query) (seen : Nat → Bool) :
    matchesIds q seen = true ↔ q.result = readIds q seen := by
  simp only [matchesIds, Bool.and_eq_true_iff, decide_eq_true_eq,
    List.all_eq_true, List.contains_iff_mem, readIds]
  constructor
  · rintro ⟨⟨order, sub⟩, other⟩
    have ordered := compactIds_ordered (names q seen)
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => False.elim (Nat.lt_asymm lt gt))
      order ordered
    apply (List.perm_ext_iff_of_nodup (order.imp Nat.ne_of_lt) (ordered.imp Nat.ne_of_lt)).mpr
    intro i
    rw [compactIds_mem]
    exact ⟨sub i, other i⟩
  · intro eq
    rw [eq]
    exact ⟨⟨compactIds_ordered _, fun i => (compactIds_mem _ i).mp⟩,
      fun i => (compactIds_mem _ i).mpr⟩

private def compare (t : Trace) (q : Query) : Bool :=
  if q.entries.all (fun e => t.seeds.contains e.1) then q.same
  else
    Yulang.ReachCertificate.check (next t.before) [q.source] q.raw &&
      q.same == matchesIds q q.raw.contains

private def check (t : Trace) (q : Query) : Bool :=
  decide (q.source < t.before.size) &&
  q.registrations.all (fun e => decide (e.1 < t.before.size) && t.root e.1 == e.2.1) &&
  Yulang.ReachCertificate.check (next t.after) [t.root q.source] q.visited &&
  matchesIds q (fun s => q.visited.contains (t.root s)) &&
  compare t q

def observeRows (t : Trace) (queries : List Query) : Bool :=
  Kernel.check t && queries.all (check t)

def observeValues (t : Trace) (a : Array Lower) (queries : List (Query × Lower)) : Bool :=
  Kernel.check t && a.size == t.before.size &&
  (List.range t.before.size).all (fun i => decide (lower a i = Lower.empty) || t.seeds.contains i) &&
  let merged := propagate t a
  queries.all (fun r => check t r.1 && decide (r.2 = readLower merged r.1.visited))

variable {g : Graph} {s : Nat} {xs : List Nat} {t : Trace} {q : Query}

private theorem visited (h : Yulang.ReachCertificate.check (next g) [s] xs) (i : Nat) :
    i ∈ xs ↔ Path g s i := by
  rw [exact_of_check h]
  constructor
  · intro path
    induction path with
    | seed mem => rw [List.mem_singleton.mp mem]; exact .start
    | step _ edge ih => exact .step ih edge
  · intro path
    induction path with
    | start => exact .seed (.head _)
    | step _ edge ih => exact .step ih edge

def originalIds (t : Trace) (q : Query) :=
  readIds q (reachable t.before q.source).contains

private theorem agreement (ok : t.accepts) (hs : q.source < t.before.size)
    (result : q.result = ids t q.entries ⟨q.source, hs⟩) (checked : compare t q) :
    q.same = true ↔ q.result = originalIds t q := by
  unfold compare at checked
  split at checked
  · rename_i seeds
    have live : Registered t q.entries := by
      intro e mem
      exact List.contains_iff_mem.mp (List.all_eq_true.mp seeds _ mem)
    exact iff_of_true checked (result.trans (compactIds_perm (project_perm ok live _)))
  · obtain ⟨raw, same⟩ := Bool.and_eq_true_iff.mp checked
    have eq : readIds q q.raw.contains = originalIds t q := by
      unfold originalIds readIds names
      apply congrArg compactIds
      apply congrArg (List.map Prod.snd)
      apply List.filter_congr
      intro e _
      rw [Bool.eq_iff_iff, List.contains_iff_mem, Std.HashSet.contains_iff_mem, mem_reachable]
      exact visited raw _
    rw [beq_iff_eq.mp same, matches_iff, eq]

/-- The compressed answer is checked in all cases. Agreement with an
original-graph query is a separate, exactly characterized observation. -/
structure Read (t : Trace) (q : Query) : Prop where
  source : q.source < t.before.size
  slots : ∀ e ∈ q.registrations, e.1 < t.before.size ∧ t.root e.1 = e.2.1
  visits : q.visited.Perm (region t ⟨q.source, source⟩)
  answer : q.result = ids t q.entries ⟨q.source, source⟩
  original : q.same = true ↔ q.result = originalIds t q

private theorem read_of_check (ok : t.accepts) (h : check t q) : Read t q := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hs, slots⟩, traversal⟩, names⟩, test⟩ := h
  let i : Fin t.before.size := ⟨q.source, hs⟩
  have walk := region_ok ok i
  have perm : q.visited.Perm (region t i) :=
    (List.perm_ext_iff_of_nodup (nodup_of_check traversal) walk.once).mpr
      fun j => (visited traversal j).trans (walk.exact j).symm
  have result : q.result = ids t q.entries i := by
    rw [(matches_iff _ _).mp names]
    unfold readIds
    exact (compactIds_perm ((collected t q.entries (nodup_of_check traversal)).symm.trans
      (perm.flatMap_right (get (index t q.entries)))))
  exact ⟨hs, slots, perm, result, agreement ok hs result test⟩

theorem observed_rows {queries : List Query} (ok : observeRows t queries) :
    Local.check t ∧ ∀ q ∈ queries, Read t q := by
  obtain ⟨checked, all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨(Kernel.check_eq t) ▸ checked,
    fun _ m => read_of_check (Kernel.accepts checked) (List.all_eq_true.mp all _ m)⟩

private theorem read_perm (a : Array Lower) {ys : List Nat} (p : xs.Perm ys) :
    readLower a xs = readLower a ys := by
  apply List.Perm.foldl_eq' p
  intro i _ j _ b
  apply Lower.equal (Lower.normal_join _ _) (Lower.normal_join _ _)
  intro tag
  simp only [Lower.has_join, or_assoc, or_comm, or_left_comm]

structure Scalar (t : Trace) (a : Array Lower) (q : Query) (b : Lower) : Prop extends Read t q where
  stored : (q.result, b) = scalar t q.entries a ⟨q.source, source⟩
  unchanged : q.same = true ↔ (q.result, b) = Region.original t q.entries a ⟨q.source, source⟩

theorem observed_values {a : Array Lower} {queries : List (Query × Lower)}
    (ok : observeValues t a queries) :
    Local.check t ∧ a.size = t.before.size ∧ Seeded t a ∧
      ∀ r ∈ queries, Scalar t a r.1 r.2 := by
  simp only [observeValues, Bool.and_eq_true_iff, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true_iff, List.contains_iff_mem, List.mem_range, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨checked, size⟩, nonempty⟩, all⟩ := ok
  have cert : Local.check t := (Kernel.check_eq t) ▸ checked
  have seeded : Seeded t a := fun i hi ne => (nonempty i hi).resolve_left ne
  refine ⟨cert, size, seeded, ?_⟩
  rintro ⟨q, b⟩ mem
  obtain ⟨test, bound⟩ := all (q, b) mem
  have h := read_of_check (Kernel.accepts checked) test
  let i : Fin t.before.size := ⟨q.source, h.source⟩
  have actual : b = readLower (propagate t a) (region t i) := bound.trans (read_perm _ h.visits)
  have noNames : Registered t ([] : List (Nat × Nat)) := by simp [Registered]
  have originalBound : b = (original t q.entries a i).2 :=
    actual.trans (congrArg Prod.snd (congrFun (scalar_eq cert noNames size seeded) i))
  refine ⟨h, Prod.ext h.answer actual, ?_⟩
  rw [Prod.ext_iff, and_iff_left originalBound]
  exact h.original

/-- CI requires equality to the original graph for every measured read.
The observation functions above can also diagnose a disagreement. -/
def checkRows (t : Trace) (queries : List Query) : Bool :=
  observeRows t queries && queries.all Query.same

def checkValues (t : Trace) (a : Array Lower) (queries : List (Query × Lower)) : Bool :=
  observeValues t a queries && queries.all (fun r => r.1.same)

theorem rows {queries : List Query} (ok : checkRows t queries) :
    Local.check t ∧ ∀ q ∈ queries, Read t q ∧ q.result = originalIds t q := by
  obtain ⟨tested, same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checked, all⟩ := observed_rows tested
  exact ⟨checked, fun q m => ⟨all q m, (all q m).original.mp (List.all_eq_true.mp same q m)⟩⟩

theorem values {a : Array Lower} {queries : List (Query × Lower)}
    (ok : checkValues t a queries) :
    Local.check t ∧ a.size = t.before.size ∧ Seeded t a ∧
      ∀ r ∈ queries, ∃ h : Scalar t a r.1 r.2,
        (r.1.result, r.2) = original t r.1.entries a ⟨r.1.source, h.source⟩ := by
  obtain ⟨tested, same⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨checked, size, seeded, all⟩ := observed_values tested
  exact ⟨checked, size, seeded, fun r m =>
    ⟨all r m, (all r m).unchanged.mp (List.all_eq_true.mp same r m)⟩⟩

end Yulang.UnifiedInference.SccProjection.Measured
