import Yulang.I144ApplicationCompositionC690

/-! Carry the exact unresolved applicability obligation through a
compositional symbolic application. The packet is not an Alternative
and is not converted into one without a proof of applicability. -/
namespace Yulang.I144.C690.SymbolicApplication
open Common (Ty Row rowEmpty)
open CommonEffectRecursiveSource (Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I143.C679.LetEta (pure comp_refl)
open FamilyComposition (Code)

structure Arrow (code : Code n) where
  accepts : (Fin n → Ty) → Computation
  returns : (Fin n → Ty) → Computation
  starts : (Fin n → Ty) → Row
  exact : ∀ v, code.read v = (Comp.arrow Common.model (accepts v) (returns v),starts v)

def inspect : (code : Code n) → Option (Arrow code)
  | .imported template => some ⟨fun v => pure (template.interpret v).accepts,
        fun v => ((template.interpret v).result,
          Yulang.I143.C680.FreeAxisFamily.row (template.interpret v).effect.declaration),
        fun _ => rowEmpty,fun _ => rfl⟩
  | _ => none

structure Packet (table : List (SymbolicCenter.Ref n)) (f x : Resolved 1) where
  fn : FamilyComposition.Certified table f
  arg : FamilyComposition.Certified table x
  arrow : Arrow fn.code

def check (table : List (SymbolicCenter.Ref n)) (f x : Resolved 1) : Option (Packet table f x) := do
  let fn ← FamilyComposition.compile table f
  let arg ← FamilyComposition.compile table x
  let arrow ← inspect fn.code
  return ⟨fn,arg,arrow⟩

variable {table : List (SymbolicCenter.Ref n)} {f x : Resolved 1}

def Packet.Holds (p : Packet table f x) (v : Fin n → Ty) : Prop :=
  Comp.le Common.model (p.arg.code.read v) (p.arrow.accepts v)

def Packet.result (p : Packet table f x) (v : Fin n → Ty) : Computation :=
  ApplicationComposition.result (p.arrow.returns v) (p.arrow.starts v)

theorem original_models (p : Packet table f x) (v : Fin n → Ty) (out : Computation) :
    FamilySemantics.Typed table (.app f x) v out ↔
      p.Holds v ∧ Comp.le Common.model (p.result v) out := by
  have function : LetComposition.Minimum (SymbolicTyping.semantics table v) [] f.embed
      (Comp.arrow Common.model (p.arrow.accepts v) (p.arrow.returns v),p.arrow.starts v) := by
    intro c
    apply (p.fn.proof v c).trans
    change Comp.le Common.model (p.fn.code.read v) c ↔ _
    exact Iff.of_eq (congrArg (fun x => Comp.le Common.model x c) (p.arrow.exact v))
  exact ApplicationComposition.exact _ [] f.embed x.embed _ _ _ _ function (p.arg.proof v) out

theorem admitted_result (p : Packet table f x) (v : Fin n → Ty) (h : p.Holds v) :
    FamilySemantics.Typed table (.app f x) v (p.result v) :=
  (original_models p v _).mpr ⟨h,comp_refl _⟩

theorem has_model_iff (p : Packet table f x) (v : Fin n → Ty) :
    (∃ out, FamilySemantics.Typed table (.app f x) v out) ↔ p.Holds v :=
  ⟨fun ⟨out,typed⟩ => ((original_models p v out).mp typed).1,
    fun h => ⟨p.result v,admitted_result p v h⟩⟩

end Yulang.I144.C690.SymbolicApplication
