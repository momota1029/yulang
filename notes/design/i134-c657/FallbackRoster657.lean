import OpaqueElection657
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134UpperGap657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655
open I133 I125Upper643

namespace C657Fallback
open C657Opaque

/-- Complete checked child roster, before visibility, nominal and name
projection, for the restricted case of rows with no where clauses. -/
def readClosedFallbackHead (e : ReadEntry) (m : ImplMethods) : Option HeadRead := do
  let (f,b) ← unique (matchingOriginalRow (staticChildSites e) m)
  let (h,w) ← readOriginalWhere f b
  if w = [] ∧ FreshHead h then some h else none

def ClosedFallbackHeadWritten (e : ReadEntry) (m : ImplMethods) (h : HeadRead) : Prop :=
  ∃ f b, RowsWithMethodsWritten m (staticChildSites e) [(f,b)] ∧
    OriginalWhereWritten f b h [] ∧ FreshHead h

theorem closed_fallback_head_exact657 (e : ReadEntry) (m : ImplMethods) (h : HeadRead) :
    readClosedFallbackHead e m = some h ↔ ClosedFallbackHeadWritten e m h := by
  constructor
  · intro r
    unfold readClosedFallbackHead at r
    obtain ⟨⟨f,b⟩,site,rest⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨other,clauses⟩,read,ans⟩ := Option.bind_eq_some_iff.mp rest
    change (if clauses = [] ∧ FreshHead other then some other else none) = some h at ans
    by_cases allowed : clauses = [] ∧ FreshHead other
    · simp only [allowed] at ans
      have heq := Option.some.inj ans
      subst h
      have ceq := allowed.1
      subst clauses
      exact ⟨f,b,(rows_with_methods_exact _ _ _).mp ((unique_exact _ _).mp site),
        (original_where_exact _ _ _ _).mp read,allowed.2⟩
    · simp [allowed] at ans
  · rintro ⟨f,b,site,w,fresh⟩
    have selected := (unique_exact _ _).mpr ((rows_with_methods_exact _ _ _).mpr site)
    have read := (original_where_exact _ _ _ _).mpr w
    simp [readClosedFallbackHead,selected,read,fresh]

def fallbackHeadVisible (e : ReadEntry) (req actual : String) (h : HeadRead) : Bool :=
  h.head.visibility.visible && h.head.nominal == actual &&
  match knownBinaryRole e h.head.role with
  | [(_,r)] => r.arity == 2 && r.declaration.method == req
  | _ => false

def readClosedFallbackRoster (e : ReadEntry) (st : LoadedMethods) :
    Option (List HeadRead) :=
  (binaryStaticImpls st).mapM (readClosedFallbackHead e)

theorem closed_fallback_roster_exact657 (e : ReadEntry) (st : LoadedMethods)
    (rows : List HeadRead) :
    readClosedFallbackRoster e st = some rows ↔
      Corresponds (ClosedFallbackHeadWritten e) (binaryStaticImpls st) rows :=
  map_read_exact (readClosedFallbackHead e) (ClosedFallbackHeadWritten e)
    (closed_fallback_head_exact657 e) _ _

/-- An auxiliary decision limited to clean literal-field heads with
the requested field absent, and no where clauses in the loaded row roster.
It does not claim final dictionary synthesis or alter the old router. -/
def runClosedLiteralFallback657 (files : List OriginalFile) (q : OriginalOccurrence) :
    Option OriginalElection := do
  let f ← readFrontier655 files q
  let s ← readUpperStatic655 files f.entry q
  let .field fld := s.terminal.receiver | none
  if s.faults = [] ∧ fld.field ≠ s.terminal.parts.method then
    let row ← readBoundRow655 f.entry s.terminal
    let hs ← readClosedFallbackRoster f.entry s.methods
    runOpaqueElection fld.field (hs.filter (fallbackHeadVisible f.entry s.terminal.parts.method row.nominal))
  else none

#print axioms closed_fallback_head_exact657
#print axioms closed_fallback_roster_exact657
end C657Fallback
