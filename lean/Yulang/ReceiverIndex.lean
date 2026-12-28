import Yulang.AssociatedOutputs

/-! §6.2. Index impls by role and the receiver constructor. The
index preserves declaration order inside a bucket. A role with a
variable head can use the original matcher, with no loss of candidates. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ReceiverIndex

open Roles (Term Impl Goal distinct candidates headMatches Matches)

abbrev Key := Nat × Option Nat
abbrev Table := Std.HashMap Key (List Impl)

def head : List Term → Option Nat
  | .app k _ :: _ => some k
  | _ => none

def key (i : Impl) : Key := (i.role, head i.head)

def read (t : Table) (k : Key) : List Impl := t[k]?.getD []

def build (xs : List Impl) : Table :=
  xs.foldr (fun i t => t.insert (key i) (i :: read t (key i))) ∅

theorem read_build (xs : List Impl) (k : Key) :
    read (build xs) k = xs.filter (fun i => decide (key i = k)) := by
  induction xs with
  | nil => simp [read, build]
  | cons i rest ih =>
    change read ((build rest).insert (key i) (i :: read (build rest) (key i))) k = _
    by_cases e : key i = k
    · subst k
      simp [read] at ih ⊢
      exact ih
    · simp [read, e, Std.HashMap.getElem?_insert] at ih ⊢
      exact ih

structure Index where
  all : List Impl
  table : Table

def compile (xs : List Impl) : Index :=
  let items := distinct xs
  ⟨items, build items⟩

def lookup (idx : Index) (g : Goal) : List Impl :=
  let choices := if (read idx.table (g.role, none)).isEmpty then
      read idx.table (g.role, head g.args)
    else idx.all
  choices.filter (fun i => headMatches i g)

private theorem same_head (i : Impl) (g : Goal) (m : Matches i g)
    (known : head i.head ≠ none) : key i = (g.role, head g.args) := by
  obtain ⟨r, σ, eq⟩ := m
  unfold key
  rw [r, ← eq]
  cases e : i.head with
  | nil => simp [e, head] at known
  | cons t ts =>
    cases t with
    | var => simp [e, head] at known
    | app => simp [head, Roles.substArgs, Term.subst]

/-- Includes missing and overlapping implementations before checking
any constraints, as well as repeated appearances of one declaration. -/
theorem exact_candidates (xs : List Impl) (g : Goal) :
    lookup (compile xs) g = candidates xs g := by
  unfold lookup compile candidates
  simp only [read_build]
  split
  next empty =>
    rw [List.filter_filter]
    apply List.filter_congr
    intro i mem
    by_cases m : Matches i g
    · have known : head i.head ≠ none := by
        intro h
        have has : i ∈ (distinct xs).filter (fun j => decide (key j = (g.role, none))) :=
          List.mem_filter.mpr ⟨mem, by simp [key, h, m.1]⟩
        simp [List.isEmpty_iff.mp empty] at has
      simp [same_head i g m known]
    · simp [m]
  next => rfl

def select (env : Roles.AssocEnv) (idx : Index) (g : Goal) : Option Roles.AssocImpl :=
  match lookup idx g with
  | [i] => env.impls.find? (fun j => j.impl == i)
  | _ => none

theorem exact_selection (env : Roles.AssocEnv) (g : Goal) :
    select env (compile env.cores) g = Outputs.select env g := by
  simp only [select, exact_candidates, Outputs.select]
  rfl

/-! §4.3, §6.2. An open anonymous record head can bind each required
field to a different variable, leaving the tail unused. Use the effective
row after shadowing and optionality have been resolved. The list of keys
gives the order of the parameter slots, independently of source order.
There is no nominal-to-record coercion in this matcher. -/
namespace RecordHead

variable {α : Type} (row : Nat → Option α)

/-- Bind the written fields, failing if any key is absent. -/
def capture : List Nat → Option (List α)
  | [] => some []
  | k :: ks => do
      let x ← row k
      let xs ← capture ks
      return x :: xs

theorem matches_iff (keys : List Nat) :
    (capture row keys).isSome = true ↔ ∀ k ∈ keys, (row k).isSome = true := by
  induction keys with
  | nil => simp [capture]
  | cons k ks ih =>
    simp only [List.forall_mem_cons, ← ih]
    cases e : row k <;> cases f : capture row ks <;> simp [capture, e, f]

/-- The selected output is the actual field type, including its entire
structure. No choice of a row tail can change it. -/
theorem projection (keys : List Nat) (values : List α) (h : capture row keys = some values)
    (i : Nat) : values[i]? = keys[i]?.bind row := by
  induction keys generalizing values i with
  | nil =>
    simp [capture] at h
    subst values
    simp
  | cons k ks ih =>
    cases e : row k <;> cases f : capture row ks <;> simp [capture, e, f] at h
    subst values
    cases i with
    | zero => simp [e]
    | succ j => simpa using ih _ f j

end RecordHead

end Yulang.UnifiedInference.QualifiedExecution.ReceiverIndex
