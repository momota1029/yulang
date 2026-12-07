import Yulang.I143FiniteUnionWitness689

/-! A checked ground vocabulary abstracts keying and closed syntax.
One does not have to change the symbolic source rules to add a new
class of faithfully represented ground types. -/
namespace Yulang.I143.C689.GroundVocabulary
open Yulang.I143.C687
open Yulang.I143.C688
open Common (Ty Equivalent)
open Core.PresenceGeneration (TyTerm)
open CommonEffectRequestGeneration (Declaration Declarations)
open CommonEffectRecursiveSource (SemanticSignature)
open FiniteGroundFamilies (unique member_unique unique_nodup mapped_nodup)
open SymbolicCenter (Ref)

structure Vocabulary (α : Type) where
  type : α → Ty
  term : α → TyTerm Empty
  key : Nat × α → Nat
  key_injective : Function.Injective key
  model : ∀ a, (term a).eval Common.model Empty.elim = type a
  reflect : ∀ a b, Equivalent (type a) (type b) ↔ a = b
  wellKinded : ∀ (k : Nat) a, (FixedSend.operation k (term a)).wellKinded = true

def named (v : Fin n → α) (r : Ref n) : Nat × α := (r.declaration,v r.center)

def value (A : Vocabulary α) (v : Fin n → α) (i : Fin n) : Ty := A.type (v i)
def encode (A : Vocabulary α) (v : Fin n → α) (r : Ref n) : Nat := A.key (named v r)

theorem exact_family_equality (A : Vocabulary α) (v : Fin n → α) :
    SymbolicFamilyRows.codesFaithfully (value A v) (encode A v) := by
  intro r h
  constructor
  · intro eq
    have hEq := A.key_injective eq
    exact ⟨congrArg Prod.fst hEq,(A.reflect _ _).mpr (congrArg Prod.snd hEq)⟩
  · rintro ⟨decl,ty⟩
    have eq := (A.reflect _ _).mp ty
    simp [encode,named,decl,eq]

def operation (A : Vocabulary α) (x : Nat × α) : Declaration Empty :=
  FixedSend.operation (A.key x) (A.term x.2)

def classes [DecidableEq α] (v : Fin n → α) (table : List (Ref n)) :=
  unique (table.map (named v))

def declarations [DecidableEq α] (A : Vocabulary α) (v : Fin n → α) (table : List (Ref n)) :
    Declarations Empty := (classes v table).map (operation A)

def indexOf [DecidableEq β] (x : β) : List β → Nat
  | [] => 0
  | a::xs => if x = a then 0 else (indexOf x xs)+1

theorem index_exact [DecidableEq β] (x : β) (xs : List β) (here : x ∈ xs) :
    xs[indexOf x xs]? = some x := by
  induction xs with
  | nil => cases here
  | cons a rest ih =>
    unfold indexOf
    split
    · rename_i same
      simp [same]
    · rename_i different
      exact ih ((List.mem_cons.mp here).resolve_left different)

def resolve [DecidableEq α] (v : Fin n → α) (table : List (Ref n)) (r : Ref n) : Nat :=
  indexOf (named v r) (classes v table)

theorem declaration_found [DecidableEq α] (A : Vocabulary α) (v : Fin n → α) (table : List (Ref n))
    (r : Ref n) (has : r ∈ table) :
    (declarations A v table)[resolve v table r]? = some (operation A (named v r)) := by
  have member : named v r ∈ classes v table :=
    (member_unique _ _).mpr (List.mem_map.mpr ⟨r,has,rfl⟩)
  simp only [declarations,resolve,List.getElem?_map,index_exact _ _ member,Option.map_some]

theorem well_formed [DecidableEq α] (A : Vocabulary α) (v : Fin n → α) (table : List (Ref n)) :
    (declarations A v table).wellKinded = true ∧ List.Nodup ((declarations A v table).map Declaration.key) := by
  constructor
  · apply List.all_eq_true.mpr
    intro d h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact A.wellKinded _ _
  · rw [declarations,List.map_map]
    exact mapped_nodup A.key (fun _ _ eq => A.key_injective eq) _ (unique_nodup _)

def signatures [DecidableEq α] (A : Vocabulary α) (v : Fin n → α) (table : List (Ref n)) :
    List SemanticSignature :=
  (declarations A v table).map (CommonEffectDeclarationInterpretation.interpret Empty.elim)

theorem signature_found [DecidableEq α] (A : Vocabulary α) (v : Fin n → α) (table : List (Ref n))
    (r : Ref n) (has : r ∈ table) :
    (signatures A v table)[resolve v table r]? =
      some (FixedSend.sig (encode A v r) (value A v r.center)) := by
  rw [signatures,List.getElem?_map,declaration_found A v table r has]
  change some (CommonEffectDeclarationInterpretation.interpret Empty.elim
    (FixedSend.operation (encode A v r) (A.term (v r.center)))) = _
  rw [FixedSend.interpret,A.model]
  rfl

end Yulang.I143.C689.GroundVocabulary
