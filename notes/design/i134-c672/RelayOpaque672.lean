import RelayIngress672

namespace Dots.I134.C672.RelayOpaque
open Dots.I134.C672 Dots.I137.C669
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def blockOpen : Bytes := [47,42]

def HasBlockOpen (raw : Bytes) : Prop :=
  ∃ a b, raw = a ++ blockOpen ++ b

def scansBlockOpen : Bytes → Bool
  | a::b::xs => ((a == 47) && (b == 42)) || scansBlockOpen (b::xs)
  | _ => false

theorem block_open_in_cons (raw : Bytes) (c : UInt8) :
    HasBlockOpen (c::raw) ↔ ((c = 47 ∧ ∃ xs, raw = 42::xs) ∨ HasBlockOpen raw) := by
  constructor
  · rintro ⟨before,after,e⟩
    cases before with
    | nil =>
      change c::raw = 47::42::after at e
      exact Or.inl ⟨(List.cons.inj e).1,after,(List.cons.inj e).2⟩
    | cons a before =>
      exact Or.inr ⟨before,after,(List.cons.inj e).2⟩
  · rintro (⟨rfl,xs,rfl⟩|⟨p,s,e⟩)
    · exact ⟨[],xs,rfl⟩
    · exact ⟨c::p,s,by simp [e]⟩

theorem scans_exact_raw_block_opener (raw : Bytes) :
    scansBlockOpen raw = true ↔ HasBlockOpen raw := by
  induction raw with
  | nil =>
    constructor
    · simp [scansBlockOpen]
    · rintro ⟨p,s,eq⟩
      cases p <;> simp [blockOpen] at eq
  | cons c raw ih =>
    rw [block_open_in_cons]
    cases raw with
    | nil => simp [scansBlockOpen,HasBlockOpen,blockOpen]
    | cons b bs =>
      simp [scansBlockOpen,ih]

def admittedByGuard (scope : ReadEntry) : Bool :=
  ([scope.file] ++ scope.children.map DirectChild.file).all
    (fun file => !scansBlockOpen file.bytes.data.toList)

def guarded (files : List OriginalFile) (path : String) (target : Bytes) : Option Ingress.Ingress := do
  let r ← readEntry files path
  if admittedByGuard r then Ingress.read files path target else none

theorem admitted_scoped_inputs_have_no_raw_block_opener (scope : ReadEntry) :
    admittedByGuard scope = true ↔ ∀ f ∈ scope.file :: scope.children.map DirectChild.file,
      ¬ HasBlockOpen f.bytes.data.toList := by
  simp [admittedByGuard,List.all_eq_true, ← Bool.not_eq_true, scans_exact_raw_block_opener]

theorem scoped_guard_is_exactly_the_conservative_exclusion (files : List OriginalFile)
    (path : String) (target : Bytes) (out : Ingress.Ingress) :
    guarded files path target = some out ↔
      (∃ scope, EntryReadWritten files path scope ∧
       ∀ f ∈ scope.file :: scope.children.map DirectChild.file,
         ¬ HasBlockOpen f.bytes.data.toList) ∧ Ingress.read files path target = some out := by
  constructor
  · intro h
    unfold guarded at h
    obtain ⟨scope,read,rest⟩ := Option.bind_eq_some_iff.mp h
    by_cases e : admittedByGuard scope = true
    · simp only [e,ite_true] at rest
      exact ⟨⟨scope,(direct_entry_exact _ _ _).mp read,(admitted_scoped_inputs_have_no_raw_block_opener _).mp e⟩,rest⟩
    · simp [e] at rest
  · rintro ⟨⟨scope,read,absence⟩,result⟩
    simp [guarded,(direct_entry_exact _ _ _).mpr read,
      (admitted_scoped_inputs_have_no_raw_block_opener _).mpr absence,result]

#print axioms block_open_in_cons
#print axioms scans_exact_raw_block_opener
#print axioms admitted_scoped_inputs_have_no_raw_block_opener
#print axioms scoped_guard_is_exactly_the_conservative_exclusion
end Dots.I134.C672.RelayOpaque
