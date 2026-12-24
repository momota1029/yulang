import Yulang.Reexports

/-! §2.6. A band-relative import uses its owner's root for the
whole namespace lookup. This step precedes the usual export check.
The meaning of a module path and file discovery remain parameters. -/
namespace Yulang.UnifiedInference.QualifiedExecution.BandImports

open Reexports (Table read)

inductive Start where
  | lexical
  | band

structure Directory where
  root : Nat → Nat
  lookup : Nat → List Nat → Option Table

def resolve (d : Directory) (start : Start) (owner : Nat) (path : List Nat)
    (name : Nat) : Option Nat := do
  let base := match start with
    | .lexical => owner
    | .band => d.root owner
  let table ← d.lookup base path
  read table false name

/-- Inner bindings cannot redirect an explicit root. -/
theorem sameBand (d : Directory) (a b : Nat) (same : d.root a = d.root b)
    (path : List Nat) (k : Nat) :
    resolve d .band a path k = resolve d .band b path k := by
  simp [resolve, same]

theorem missing (d : Directory) (a : Nat) (path : List Nat)
    (absent : d.lookup (d.root a) path = none) (k : Nat) :
    resolve d .band a path k = none := by
  simp [resolve, absent]

theorem selected (d : Directory) (a : Nat) (path : List Nat)
    (t : Table) (found : d.lookup (d.root a) path = some t) (k i : Nat) :
    resolve d .band a path k = some i ↔
      ∃ entry, t k = some entry ∧ entry.origin = i := by
  cases h : t k <;> simp [resolve, found, Reexports.read, h]

end Yulang.UnifiedInference.QualifiedExecution.BandImports
