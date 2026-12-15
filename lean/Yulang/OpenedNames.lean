import Yulang.Reexports

/-! §2.1, §2.4. At one lexical position, candidates for each spelling
have already been collected and interned. Eligible local headers have
distinct keys even when the spelling is identical. Explicit-import
collisions with local declarations have already been rejected. -/
namespace Yulang.UnifiedInference.QualifiedExecution.OpenedNames

open FileSearch
open FileModules (Body exports)
open Reexports (Alias Table read table)
open WithScope (resolve)
open LexicalFiles (UsesOnly)
open FieldInference (Term Layout shapes)
open DictionaryParameters
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

structure Candidates where
  beforeNewestFirst : List Nat
  forward : List Nat
  named : Option Nat
  globs : List Nat

def priority (c : Candidates) : Option Nat :=
  c.beforeNewestFirst.head? <|> c.forward.head? <|> c.named

/-- A glob contributes at most one occurrence of each spelling per
namespace. It contributes nothing when the spelling is not exported. -/
def origins (t : Table) (c : Candidates) := c.globs.filterMap (read t false)

def unique : List Nat → Option Nat
  | [] => none
  | i :: more => if more.all (· == i) then some i else none

def choose (t : Table) (c : Candidates) : Option Nat :=
  match priority c with
  | some k => read t false k
  | none => unique (origins t c)

theorem preceding (t : Table) (k : Nat) (prev forward : List Nat) (glob : List Nat) :
    choose t ⟨k :: prev, forward, none, glob⟩ = read t false k := by
  rfl

theorem forward (t : Table) (k : Nat) (rest glob : List Nat) :
    choose t ⟨[], k :: rest, none, glob⟩ = read t false k := by
  rfl

theorem named (t : Table) (k : Nat) (glob : List Nat) :
    choose t ⟨[], [], some k, glob⟩ = read t false k := by
  rfl

theorem unique_exact (xs : List Nat) (i : Nat) :
    unique xs = some i ↔ i ∈ xs ∧ ∀ j ∈ xs, j = i := by
  cases xs with
  | nil => simp [unique]
  | cons x xs =>
    simp [unique]
    grind

/-- Several routes to one definition are unambiguous, irrespective of
their order. Ambiguity requires two different original declarations. -/
theorem globs_exact (t : Table) (c : Candidates) (h : priority c = none) (i : Nat) :
    choose t c = some i ↔
      (∃ k ∈ c.globs, read t false k = some i) ∧
        ∀ k ∈ c.globs, ∀ j, read t false k = some j → j = i := by
  simp [choose, h, unique_exact, origins, List.mem_filterMap]
  grind

def Allowed (t : Table) (c : Candidates) : Prop :=
  match priority c with
  | some k => ∃ i, read t false k = some i
  | none => ∃ i, (∃ k ∈ c.globs, read t false k = some i) ∧
      ∀ k ∈ c.globs, ∀ j, read t false k = some j → j = i

/-- A conflict at an unused spelling does not enter the check.
Free occurrences under lambdas and handler arms do enter it. -/
theorem resolve_exact (candidates : Nat → Candidates) (client : Term n Key Atom)
    (t : Table) (depth : Nat) :
    (resolve (fun k => choose t (candidates k)) depth client).isSome = true ↔
      UsesOnly (fun k => Allowed t (candidates k)) depth client := by
  apply LexicalFiles.resolve_exact
  intro k
  simp only [Allowed, Option.isSome_iff_exists]
  split
  · rename_i h
    simp [choose, h]
  · rename_i h
    simp only [globs_exact t _ h]

theorem ambiguous (t : Table) (c : Candidates) (h : priority c = none)
    (nonempty : origins t c ≠ []) :
    choose t c = none ↔ ∃ i ∈ origins t c, ∃ j ∈ origins t c, i ≠ j := by
  have did := List.exists_mem_of_ne_nil _ nonempty
  simp only [choose, h]
  rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists]
  simp only [unique_exact]
  grind

variable (disk : Disk (Body n Key Atom)) (entry : Path) (root : File (Body n Key Atom))
  (path : List String) (wide : Nat → Bool) (aliases : List Alias)
  (candidates : Nat → Candidates) (client : Term n Key Atom)

def expand : Option (Term n Key Atom) := do
  let dest ← FileSearch.follow disk [] true entry root path
  let t ← table (exports dest.body) wide aliases
  resolve (fun k => choose t (candidates k)) 0 client

theorem expand_exact :
    (expand disk entry root path wide aliases candidates client).isSome = true ↔
      ∃ dest t, Route disk [] true entry root dest path ∧
        table (exports dest.body) wide aliases = some t ∧
        UsesOnly (fun k => Allowed t (candidates k)) 0 client := by
  simp only [expand, bind, Option.isSome_bind, Option.any_eq_true, resolve_exact,
    follow_exact, ← exists_and_left]

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
  (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (requires : List Roles.Goal)

def infer : Option (Artifact δ Γ α) :=
  (expand disk entry root path wide aliases candidates client).bind fun target =>
    LexicalFiles.infer disk entry root path target δ p Γ ctx requires

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ)
    (ok : infer disk entry root path wide aliases candidates client δ p Γ ctx requires = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∃ dest t, Route disk [] true entry root dest path ∧
      table (exports dest.body) wide aliases = some t ∧
      UsesOnly (fun k => Allowed t (candidates k)) 0 client) ∧
    (∃ target, expand disk entry root path wide aliases candidates client = some target ∧
      LexicalFiles.infer disk entry root path target δ p Γ ctx requires = some out) ∧
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ requires g → Resolved δ σ g) ∧ RecursiveExecution.LinkedDecls δ.core := by
  obtain ⟨target,h,checked⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨(expand_exact ..).mp (by simp [h]), ⟨target,h,checked⟩,
    (LexicalFiles.sound disk entry root path target δ p Γ ctx requires out σ c env depth
      valid checked typed inputs).2.2⟩

end Yulang.UnifiedInference.QualifiedExecution.OpenedNames
