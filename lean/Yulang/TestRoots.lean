import Fresh.UnionReach
import Yulang.UnifiedInference

/-!
§2.3. Resolved initializer dependencies and output in test mode.
An initializer is a closed observation after resolving its inputs.
A terminal operation either resumes, emits and resumes, or fails this
root. The terminal policy and the dependency graph are inputs.
-/
namespace Yulang.UnifiedInference.TestRoots

open Fresh.Components Fresh.Interval.UnionFlow
open Directed OperationalTyping InfiniteOperationalCorrespondence
open InfiniteRowHygiene (BoundedBy)
open RecursiveRows (SetRow)

variable {n : Nat} {Key Atom A : Type}

/-- Resolved bindings of a test module, in declaration order. A value
binding may itself hold a function. A helper has a parameter list. -/
inductive Binding
  | value (position : Nat)
  | helper (position : Nat)

def roots (bindings : List Binding) : List Nat :=
  bindings.filterMap fun
    | .value i => some i
    | .helper _ => none

theorem mem_roots (bindings : List Binding) (i : Nat) :
    i ∈ roots bindings ↔ .value i ∈ bindings := by
  unfold roots
  induction bindings with
  | nil => simp
  | cons b bs ih => cases b <;> simp only [List.filterMap_cons, List.mem_cons,
      Binding.value.injEq, ih, reduceCtorEq, false_or]

theorem roots_insert_helper (before after : List Binding) (i : Nat) :
    roots (before ++ .helper i :: after) = roots (before ++ after) := by
  simp [roots]

/-- The graph can contain vertices with no initializer, including helpers
in a recursive group. Only initializer positions occur in order. -/
def select (g : Graph) (order : List Nat) (root : Nat) :=
  let needed := reach g [root]
  order.filter fun i => decide (i ∈ needed)

theorem selected (g : Graph) (order : List Nat) (root i : Nat) :
    i ∈ select g order root ↔ i ∈ order ∧ Path g root i := by
  simp [select, path]

theorem selected_once (g : Graph) (order : List Nat) (root : Nat) (one : order.Nodup) :
    (select g order root).Nodup ∧ (select g order root).Sublist order :=
  ⟨one.filter _, List.filter_sublist⟩

/-- Test 2 reads initializer 0 through helper 1. The helper has no
initializer and gets no test run of its own. -/
theorem through_helper :
    (roots [.value 0, .helper 1, .value 2]).map (select [(2,1), (1,0)] [0,2]) =
      [[0], [0,2]] := by
  simp [roots, select, reach, walk, next, Scan.bump]

inductive Step (Atom : Type)
  | answer (value : Atom)
  | write (reply : Atom)
  | fail

abbrev Policy (n : Nat) (Key Atom : Type) := Occurrence n Key → Atom → Step Atom

structure Failure (n : Nat) (Key Atom : Type) where
  atOp : Occurrence n Key
  writes : List (Occurrence n Key × Atom)

/-- A pass is silent. A failure retains just the writes in its own
prefix. In particular the failed continuation is not invoked. -/
def capture (terminal : Policy n Key Atom) :
    Computation n Key Atom Atom A → Option (Failure n Key Atom)
  | .pure _ => none
  | .request mark arg k =>
    match terminal mark arg with
    | .answer v => capture terminal (k v)
    | .write v => (capture terminal (k v)).map fun f =>
        { f with writes := (mark, arg) :: f.writes }
    | .fail => some ⟨mark, []⟩

theorem failure_bound (terminal : Policy n Key Atom) (r : SetRow n Key)
    (t : Computation n Key Atom Atom A) (valid : BoundedBy r t)
    (f : Failure n Key Atom) (failed : capture terminal t = some f) :
    r f.atOp ∧ ∀ w ∈ f.writes, r w.1 := by
  induction t generalizing f with
  | pure => contradiction
  | request mark arg k ih =>
    rw [capture] at failed
    split at failed
    · exact ih _ (valid.2 _) f failed
    · obtain ⟨prior, ran, rfl⟩ := Option.map_eq_some_iff.mp failed
      have tail := ih _ (valid.2 _) prior ran
      exact ⟨tail.1, fun w h => (List.mem_cons.mp h).elim
        (fun eq => eq.symm ▸ valid.1) (tail.2 w)⟩
    · cases failed
      exact ⟨valid.1, fun _ h => nomatch h⟩

/-- Each element of the report retains its own root, even if multiple
initializers share the same source spelling. -/
def failures (run : Nat → Option (Failure n Key Atom)) (roots : List Nat) :=
  roots.filterMap fun root => (run root).map (root, ·)

theorem isolate (run : Nat → Option (Failure n Key Atom)) (before after : List Nat) :
    failures run (before ++ after) = failures run before ++ failures run after := by
  simp only [failures, List.filterMap_append]

theorem reported (run : Nat → Option (Failure n Key Atom)) (roots : List Nat)
    (root : Nat) (f : Failure n Key Atom) :
    (root,f) ∈ failures run roots ↔ root ∈ roots ∧ run root = some f := by
  simp [failures, List.mem_filterMap, Option.map_eq_some_iff]

theorem reported_value (run : Nat → Option (Failure n Key Atom)) (bindings : List Binding)
    (root : Nat) (f : Failure n Key Atom) :
    (root, f) ∈ failures run (roots bindings) ↔ .value root ∈ bindings ∧ run root = some f := by
  rw [reported, mem_roots]

theorem counted (run : Nat → Option (Failure n Key Atom)) (roots : List Nat) :
    (roots.filter (fun i => (run i).isNone)).length + (failures run roots).length =
      roots.length := by
  unfold failures
  induction roots with
  | nil => rfl
  | cons i roots ih =>
    cases h : run i <;> simp [h, Nat.succ_add, ← Nat.add_assoc, ih]

/-- In the two-binding case a passing write is silent and only the
failing binding's own prefix is published. Either set of responses may
ignore the continuation after the failure. -/
theorem separate_outputs (terminal : Policy n Key Atom)
    (out check : Occurrence n Key) (good bad yes no reply : Atom)
    (wroteGood : terminal out good = .write reply)
    (wroteBad : terminal out bad = .write reply)
    (succeeded : terminal check yes = .answer reply)
    (aborted : terminal check no = .fail)
    (suffix : Atom → Computation n Key Atom Atom Unit) :
    let first : Computation n Key Atom Atom Unit :=
      .request out good (fun _ => .request check yes (fun _ => .pure ()))
    let second : Computation n Key Atom Atom Unit :=
      .request out bad (fun _ => .request check no suffix)
    failures (fun i => capture terminal (if i = 0 then first else second)) [0,1] =
      [(1, ⟨check, [(out, bad)]⟩)] := by
  simp [failures, capture, wroteGood, wroteBad, succeeded, aborted]

variable [DecidableEq Key]

def observe (terminal : Policy n Key Atom) (g : Graph) (order : List Nat)
    (layout : Nat → Shape) (unit : Atom)
    (init : ∀ i, Expr n Key Atom [] (layout i)) (root : Nat) :=
  capture terminal (eval Env.nil (orderedMap layout unit init (select g order root)))

/-- Replacing an initializer outside the dependency cone cannot alter
the verdict or output of this test. No purity premise on the replacement. -/
theorem independent (terminal : Policy n Key Atom) (g : Graph) (order : List Nat)
    (layout : Nat → Shape) (unit : Atom)
    (a b : ∀ i, Expr n Key Atom [] (layout i)) (root : Nat)
    (agree : ∀ i ∈ order, Path g root i → a i = b i) :
    observe terminal g order layout unit a root = observe terminal g order layout unit b root := by
  have eq : ∀ xs, (∀ i ∈ xs, a i = b i) →
      orderedMap layout unit a xs = orderedMap layout unit b xs := by
    intro xs
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro h
      rw [orderedMap, orderedMap, h x (.head _), ih (fun i m => h i (.tail _ m))]
  unfold observe
  rw [eq _ (fun i h => agree i ((selected ..).mp h).1 ((selected ..).mp h).2)]

/-- Only the reachable initializers need to fit this test's row.
The suite may contain other tests with unrelated effects. -/
theorem report_sound (terminal : Policy n Key Atom) (g : Graph) (order roots : List Nat)
    (layout : Nat → Shape) (unit : Atom)
    (init : ∀ i, Expr n Key Atom [] (layout i)) (ty : Nat → CoreType n Key)
    (root : Nat) (r : SetRow n Key) (f : Failure n Key Atom)
    (typed : ∀ i ∈ order, Path g root i →
      Instance (infer (α := Empty) [] (.last (init i))) Empty.elim (ty i, r))
    (failed : (root, f) ∈ failures (observe terminal g order layout unit init) roots) :
    root ∈ roots ∧ r f.atOp ∧ ∀ w ∈ f.writes, r w.1 := by
  obtain ⟨member, result⟩ := (reported ..).mp failed
  have ok := orderedMap_infer layout unit init ty r (select g order root) (fun i h =>
    typed i ((selected ..).mp h).1 ((selected ..).mp h).2)
  have bound := (orderedMap_bound layout unit init r (select g order root)).mpr
    (orderedMap_sound layout unit init _ r _ ok)
  exact ⟨member, failure_bound terminal r _ bound f result⟩

end Yulang.UnifiedInference.TestRoots
