import Yulang.I144StructuralRecordGapC693

/-! Exact sourced signature schema, with constructor-independent scopes.
The variable centres and evaluated closed annotations are distinct sources. -/
namespace Yulang.I144.C693.GenericFamily
open CommonEffectRecursiveSource (SemanticSignature)
open CommonEffectRequestGeneration (localEnv)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C687 Yulang.I143.C688 Yulang.I143.C689

inductive Centre (n locals : Nat) where
  | fixed (value : Common.Ty)
  | parameter (position : Fin n)
  | authored (term : TyTerm (Empty ⊕ Fin locals))

def Centre.eval (v : Fin n → Common.Ty) (l : Fin locals → Common.Ty) : Centre n locals → Common.Ty
  | .fixed x => x
  | .parameter i => v i
  | .authored t => t.eval Common.model (localEnv Empty.elim l)

structure Decl (n : Nat) where
  locals : Nat
  key : Nat
  extra : List Nat
  arg : Centre n locals
  result : Centre n locals

def Decl.interpret (v : Fin n → Common.Ty) (d : Decl n) : SemanticSignature where
  locals := d.locals
  input l := d.arg.eval v l
  output l := d.result.eval v l
  key := d.key
  extra := d.extra

def semantics (table : List (Decl n)) (v : Fin n → Common.Ty) : List SemanticSignature :=
  table.map (Decl.interpret v)

def fromFamily (table : List (SymbolicCenter.Ref n)) : List (Decl n) :=
  table.map fun r => ⟨0,r.declaration,[],.fixed FixedSend.unit,.parameter r.center⟩

theorem from_family_length (table : List (SymbolicCenter.Ref n)) :
    (fromFamily table).length = table.length := by simp [fromFamily]

theorem from_family_semantics (table : List (SymbolicCenter.Ref n)) (v : Fin n → Common.Ty) :
    semantics (fromFamily table) v = SymbolicTyping.semantics table v := by
  simp only [semantics,fromFamily,SymbolicTyping.semantics,List.map_map]
  rfl

theorem from_family_locals (table : List (SymbolicCenter.Ref n)) :
    ∀ d ∈ fromFamily table, d.locals = 0 := by
  intro d mem
  obtain ⟨r,_,matchD⟩ := List.mem_map.mp mem
  rw [← matchD]

end Yulang.I144.C693.GenericFamily
