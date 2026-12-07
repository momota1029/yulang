import Yulang.I143StructuredKeys689

/-! Faithful per-valuation table for structural family instances.
The table coalesces exact equivalents only after selecting the
valuation; actual resolved lookup and raw formula are still used. -/
namespace Yulang.I143.C689.StructuredTable
open Yulang.I143.C687
open Yulang.I143.C688
open StructuredKeys (Shape Class specialise)
open CommonEffectRequestGeneration (Declaration Declarations)
open Yulang.I142.C677 (Input raw infer syntaxContext Declarative)
open Yulang.I141.C675 (Resolved)
open CommonEffectRecursiveGeneration (generate decl₂)
open CommonEffectDeclarationInterpretation (renameAll)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open FiniteGroundFamilies (unique member_unique unique_nodup mapped_nodup sourceBody)

def operation (x : Class) : Declaration Empty := FixedSend.operation x.key x.arg.term

def classes (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) : List Class :=
  unique (refs.map (specialise v))

def decls (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) : List (Declaration Empty) :=
  (classes v refs).map operation

def indexOf (x : Class) : List Class → Nat
  | [] => 0
  | h::tail => if x = h then 0 else (indexOf x tail) + 1

theorem indexOf_exact (x : Class) (xs : List Class) (mem : x ∈ xs) :
    xs[indexOf x xs]? = some x := by
  induction xs with
  | nil => cases mem
  | cons h tail ih =>
    unfold indexOf
    split
    · rename_i eq
      simp [eq]
    · rename_i no
      exact ih ((List.mem_cons.mp mem).resolve_left no)

def resolve (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n) : Nat :=
  indexOf (specialise v x) (classes v refs)

theorem resolved (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n)
    (p : x ∈ refs) : (decls v refs)[resolve v refs x]? = some (operation (specialise v x)) := by
  have there : specialise v x ∈ classes v refs :=
    (member_unique _ _).mpr (List.mem_map.mpr ⟨x,p,rfl⟩)
  simp only [decls,resolve,List.getElem?_map,indexOf_exact _ _ there,Option.map_some]

def input (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n) : Input 1 :=
  ⟨decls v refs,[],sourceBody (resolve v refs x)⟩

theorem unique_keys (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) :
    ((decls v refs).map Declaration.key).Nodup := by
  rw [decls,List.map_map]
  exact mapped_nodup Class.key StructuredKeys.keys_inj _ (unique_nodup _)

theorem admissible (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n) :
    (input v refs x).Admissible := by
  constructor
  · unfold input decls Declarations.wellKinded
    apply List.all_eq_true.mpr
    intro t p
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp p
    cases h : q.arg <;> simp [operation,h,FixedSend.operation,Declaration.wellKinded,
      Shape.term,CommonEffectRequestGeneration.typeWellKinded] <;> rfl
  · exact unique_keys v refs

def singleton (v : Fin n → Shape) (x : SymbolicCenter.Ref n) : Input 1 :=
  FixedSend.input (specialise v x).key (v x.center).term

theorem actual_raw (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n)
    (p : x ∈ refs) : raw (input v refs x) = raw (singleton v x) := by
  have h := resolved v refs x p
  simp [raw,input,singleton,sourceBody,FixedSend.input,syntaxContext,Resolved.embed,
    generate,decl₂,renameAll,List.getElem?_map,h,operation,FixedSend.operation]
  rfl

theorem receipt_same (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n)
    (p : x ∈ refs) : DirectReceipt.checked (input v refs x) = DirectReceipt.checked (singleton v x) := by
  simp only [DirectReceipt.checked,DirectReceipt.clauses?,DirectReceipt.initial,DirectReceipt.second,
    actual_raw v refs x p]

theorem model_exact (v : Fin n → Shape) (refs : List (SymbolicCenter.Ref n)) (x : SymbolicCenter.Ref n)
    (p : x ∈ refs) (out : Computation) :
    Declarative (input v refs x) out ↔ Comp.le Common.model (FixedSend.minimum (specialise v x).key (v x.center).ty) out := by
  rw [← Yulang.I142.C677.raw_models_exact142,actual_raw v refs x p,Yulang.I142.C677.raw_models_exact142]
  rw [singleton,FixedSend.authored,StructuredKeys.eval_term]

end Yulang.I143.C689.StructuredTable
