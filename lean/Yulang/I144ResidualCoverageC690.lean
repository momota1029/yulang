import Yulang.I144ResidualControlsC690

/-! Completeness of one independently described compositional family
component. This is not F and does not replace F's static definition.
The compiler returns an exact internal residual; the resulting
semantic principal scheme is valuation-indexed. -/
namespace Yulang.I144.C690.ResidualCoverage
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Common (Ty)
open Inference (Base)

inductive Supported (table : List (SymbolicCenter.Ref n)) : Resolved 1 → Prop where
  | literal (b : Base) : Supported table (.lit b)
  | emptyRecord : Supported table .emptyRecord
  | imported {s : SymbolicEntry.Sites} {r : SymbolicCenter.Ref n} :
      table[s.request]? = some r → table[s.handler]? = some r →
      Supported table (SymbolicEntry.author s)
  | pair : Supported table a → Supported table b → Supported table (.pair a b)
  | variant (l : Nat) : Supported table t → Supported table (.variant l t)
  | pureGuard : Supported table a → Supported table b → Supported table (.branch (.lit .bool) a b)
  | applied {s : SymbolicEntry.Sites} {r : SymbolicCenter.Ref n} :
      table[s.request]? = some r → table[s.handler]? = some r →
      Supported table x → Supported table (.app (SymbolicEntry.author s) x)

theorem imported_compiles (table : List (SymbolicCenter.Ref n)) (sites : SymbolicEntry.Sites)
    (ref : SymbolicCenter.Ref n) (request : table[sites.request]? = some ref)
    (handler : table[sites.handler]? = some ref) :
    ∃ p cap, FamilyComposition.compile table (SymbolicEntry.author sites) = some p ∧
      p.code = .imported cap := by
  obtain ⟨p,ret⟩ := FamilyComposition.returns_on_composition table _
    (FamilyComposition.Covered.importedAtom request handler)
  refine ⟨p,?_⟩
  have actual := ret

  change FamilyComposition.fromLegacy table (SymbolicEntry.author sites) = some p at ret
  unfold FamilyComposition.fromLegacy at ret
  split at ret
  · rename_i answer eq
    have same := Option.some.inj ret
    subst p
    exact ⟨answer.template,actual,rfl⟩
  · contradiction

theorem covers (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (shape : Supported table t) :
    ∃ p, ResidualComposition.compile table t = some p := by
  induction shape with
  | literal b => exact ⟨_,rfl⟩
  | emptyRecord => exact ⟨_,rfl⟩
  | @imported sites ref key arm =>
    obtain ⟨p,_,ret,_⟩ := imported_compiles table sites ref key arm
    change ∃ out, (FamilyComposition.compile table (SymbolicEntry.author sites)).map
      ResidualComposition.ready = some out
    simp [ret]
  | pair _ _ left right =>
    obtain ⟨p,first⟩ := left
    obtain ⟨q,second⟩ := right
    simp [ResidualComposition.compile,first,second]
  | variant l _ child =>
    obtain ⟨p,ret⟩ := child
    simp [ResidualComposition.compile,ret]
  | pureGuard _ _ left right =>
    obtain ⟨p,first⟩ := left
    obtain ⟨q,second⟩ := right
    simp [ResidualComposition.compile,first,second]
  | @applied _ sites ref key arm _ child =>
    obtain ⟨p,cap,ret,view⟩ := imported_compiles table sites ref key arm
    obtain ⟨q,also⟩ := child
    cases p with
    | mk code proof =>
      change code = .imported cap at view
      subst code
      simp [ResidualComposition.compile,ret,also]

variable {table : List (SymbolicCenter.Ref n)} {t : Resolved 1}
def indexed (p : ResidualComposition.Packet table t) : IndexedResumption.ModelScheme table t :=
  ⟨fun v => { _u : Unit // p.ir.holds v },fun v _ => p.ir.read v,fun v p1 =>
    (p.exact v _).mpr ⟨p1.property,Yulang.I143.C679.LetEta.comp_refl _⟩⟩

theorem principal_all_models (table : List (SymbolicCenter.Ref n)) (t : Resolved 1) (shape : Supported table t) :
    ∃ p, ResidualComposition.compile table t = some p ∧
      ∀ v out, FamilySemantics.Typed table t v out ↔ (indexed p).Covers v out := by
  obtain ⟨p,ret⟩ := covers table t shape
  refine ⟨p,ret,fun v out => (p.exact v out).trans ?_⟩
  exact ⟨fun ⟨h,sub⟩ => ⟨⟨(),h⟩,sub⟩,fun ⟨w,sub⟩ => ⟨w.property,sub⟩⟩

end Yulang.I144.C690.ResidualCoverage
