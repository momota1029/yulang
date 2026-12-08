import Yulang.I144FamilySemanticsC690

/-! A compositional implementation component for the fixed I-144 scope.
The returned tree is internal data. It preserves C689's explicit
symbolic centre through all constructors and does not re-recognize a
handler per example or add a new public syntax. -/
namespace Yulang.I144.C690.FamilyComposition
open Common (Ty)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure)
open Inference (Base)
open FamilySemantics (Exact productComp unionComp)

inductive Code (n : Nat) where
  | literal : Base → Code n
  | emptyRecord : Code n
  | imported : OuterSymbolic.Signature n → Code n
  | pair : Code n → Code n → Code n
  | variant : Nat → Code n → Code n
  | union : Code n → Code n → Code n

def Code.read (v : Fin n → Ty) : Code n → Computation
  | .literal b => pure (.base b)
  | .emptyRecord => pure Common.model.exactEmpty
  | .imported s => (s.interpret v).numeric
  | .pair a b => productComp (a.read v) (b.read v)
  | .variant l a => (Common.variant l (a.read v).1,(a.read v).2)
  | .union a b => unionComp (a.read v) (b.read v)

structure Certified (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) where
  code : Code n
  proof : Exact table t (fun v => code.read v)

def fromLegacy (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) :
    Option (Certified table t) :=
  match ret : OuterSymbolic.infer (s := 1) (.family ⟨table,t⟩) with
  | .symbolic p => some ⟨.imported p.template,FamilySemantics.legacy_exact ⟨table,t⟩ p ret⟩
  | _ => none

def compile (table : List (SymbolicCenter.Ref n)) : (t : Resolved 1) → Option (Certified table t)
  | .lit b => some ⟨.literal b,FamilySemantics.literal table b⟩
  | .emptyRecord => some ⟨.emptyRecord,FamilySemantics.empty_record table⟩
  | .pair a b => do
    let pa ← compile table a
    let pb ← compile table b
    some ⟨.pair pa.code pb.code,FamilySemantics.pair table a b _ _ pa.proof pb.proof⟩
  | .variant l a => do
    let pa ← compile table a
    some ⟨.variant l pa.code,FamilySemantics.variant table l a _ pa.proof⟩
  | .branch (.lit .bool) a b => do
    let pa ← compile table a
    let pb ← compile table b
    some ⟨.union pa.code pb.code,FamilySemantics.pure_branch table a b _ _ pa.proof pb.proof⟩
  | t => fromLegacy table t

theorem returned_principal (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (p : Certified table t) (_ret : compile table t = some p)
    (v : Fin n → Ty) (out : Computation) :
    FamilySemantics.Typed table t v out ↔ Core.PresenceGeneration.Comp.le Common.model (p.code.read v) out :=
  p.proof v out

/-- A compositional coverage lemma, not the overall F. The existing
source correspondence is used for an unresolved family primitive.
All other cases have ordinary type formation independent of solving. -/
inductive Covered (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Prop where
  | literal (b : Base) : Covered table (.lit b)
  | emptyRecord : Covered table .emptyRecord
  | importedAtom {s : SymbolicEntry.Sites} {ref : SymbolicCenter.Ref n} :
      table[s.request]? = some ref → table[s.handler]? = some ref →
      Covered table (SymbolicEntry.author s)
  | pair : Covered table a → Covered table b → Covered table (.pair a b)
  | variant (label : Nat) : Covered table a → Covered table (.variant label a)
  | pureIf : Covered table a → Covered table b → Covered table (.branch (.lit .bool) a b)

theorem returns_on_composition (table : List (SymbolicCenter.Ref n)) (t : Resolved 1)
    (allowed : Covered table t) : ∃ p, compile table t = some p := by
  induction allowed with
  | literal b => exact ⟨_,rfl⟩
  | emptyRecord => exact ⟨_,rfl⟩
  | @importedAtom sites ref request handler =>
    let i : SymbolicEntry.Input n := ⟨table,SymbolicEntry.author sites⟩
    obtain ⟨a,known⟩ := SymbolicTyping.aligned_returns i ⟨sites,ref,rfl,request,handler⟩
    let exp := OuterSymbolic.exported a
    have returned := (OuterSymbolic.return_exact (s := 1) i exp).mpr ⟨known,rfl⟩
    change ∃ p, compile table i.ast = some p
    have dispatch : compile table i.ast = fromLegacy table i.ast := rfl
    rw [dispatch]
    unfold fromLegacy
    split
    · exact ⟨_,rfl⟩
    · rename_i e
      rw [returned] at e
      exact False.elim (e exp rfl)
  | pair _ _ left right =>
    obtain ⟨a,yes⟩ := left
    obtain ⟨b,also⟩ := right
    simp [compile,yes,also]
  | variant label _ ih =>
    obtain ⟨a,yes⟩ := ih
    simp [compile,yes]
  | pureIf _ _ left right =>
    obtain ⟨a,yes⟩ := left
    obtain ⟨b,also⟩ := right
    simp [compile,yes,also]

end Yulang.I144.C690.FamilyComposition
