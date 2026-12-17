import Yulang.DispatchReplay
import Yulang.InstantiatedDispatch

/-!
# Recheck Rust's specialized keys without replaying its two worklists

The observation consists of the original predecessor lists, the static
sources and the extra bindings of one application, with repeated formal
ports left intact. A single closure on combined seeds is independent of
the compiled table and of the scattering of parameters. A successful
check validates every port, including sites without a widening.
-/
namespace Yulang.UnifiedInference.InstantiatedReplay

open Fresh (Base)
open SccProjection (Bounded)
open SccProjection.Broadcast (marked)
open DispatchRepresentation (Wider minHit mayExceed root Reached)
open DispatchReplay (Snapshot wellFormed mask mask_eq)
open AssociatedBounds (Query)
open InstantiatedDispatch

private def matchesBase (q : Query Nat) (xs : Bindings) (b : Base) : Nat → Bool :=
  let lo := mask q.graph fun j => minHit q.cap q.terms b j || hit xs b j
  let hi := mask q.graph fun j => mayExceed q.cap q.terms b j || over xs b j
  fun i => lo.testBit i && !hi.testBit i

private theorem any_seed (q : Query Nat) (i : Nat) (ok : Bounded q.graph)
    (lt : i < q.graph.size) (f g : Nat → Bool) :
    (mask q.graph (fun j => f j || g j)).testBit i ↔
    Reached (root q i) f ∨ Reached (root q i) g := by
  rw [mask_eq ok lt, marked _ ok lt]
  simp only [Bool.or_eq_true, and_or_left, exists_or]
  rfl

theorem matches_iff (q : Query Nat) (xs : Bindings) {i : Nat} (ok : Bounded q.graph)
    (lt : i < q.graph.size) (b : Base) :
    matchesBase q xs b i ↔ FixedAt q xs i b := by
  simp only [matchesBase, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    any_seed q i ok lt, not_or, criterion]

def decisions (q : Query Nat) (xs : Bindings) : Nat → Option Base :=
  let wide := matchesBase q xs .float
  let rational := matchesBase q xs .rat
  fun i => if wide i then some .float else if rational i then some .rat else none

theorem decisions_eq (q : Query Nat) {xs : Bindings} {i : Nat} (ok : Bounded q.graph)
    (lt : i < q.graph.size) (valid : Valid q.graph.size xs) :
    decisions q xs i = InstantiatedDispatch.specialize (prepare q) xs i := by
  simp only [decisions, InstantiatedDispatch.specialize, InstantiatedDispatch.read,
    prepare, InstantiatedDispatch.apply]
  rw [Bool.eq_iff_iff.mpr ((matches_iff q xs ok lt .float).trans
        (merge_iff q ok lt valid _).symm),
      Bool.eq_iff_iff.mpr ((matches_iff q xs ok lt .rat).trans
        (merge_iff q ok lt valid _).symm)]
  rfl

def check (s : Snapshot) (xs : Bindings) (actual : List (Option Base)) : Bool :=
  wellFormed s && xs.all (fun x => decide (x.1 < s.edges.size)) &&
  decide (actual = (List.range s.edges.size).map (decisions (s.query 0) xs))

variable {s : Snapshot} {actual : List (Option Base)} {xs : Bindings}

theorem check_iff (start : Nat) :
    check s xs actual ↔ DispatchReplay.Valid s ∧ Valid s.edges.size xs ∧
    actual = (List.range s.edges.size).map (InstantiatedDispatch.specialize (prepare (s.query start)) xs) := by
  have anyStart : decisions (s.query 0) xs = decisions (s.query start) xs := rfl
  simp only [check, Bool.and_eq_true, DispatchReplay.wellFormed_iff, List.all_eq_true,
    decide_eq_true_eq, and_assoc, anyStart, Valid]
  apply and_congr_right
  intro valid
  apply and_congr_right
  intro env
  rw [List.map_congr_left (f := decisions (s.query start) xs)
    (g := InstantiatedDispatch.specialize (prepare (s.query start)) xs)
    (fun _ m => decisions_eq _ valid.bounded (List.mem_range.mp m : _ < s.edges.size) env)]

theorem selects (ok : check s xs actual) {i : Nat} (lt : i < s.edges.size) (b : Base) :
    actual[i]? = some (some b) ↔ Wider b ∧ FixedAt (s.query i) xs i b := by
  obtain ⟨wf, env, rfl⟩ := (check_iff i).mp ok
  simpa [lt] using read_iff (s.query i) wf.bounded lt env b

end Yulang.UnifiedInference.InstantiatedReplay
